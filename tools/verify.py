"""Verify an unpacked WAVL release candidate in disposable project directories."""

import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent.parent
EPOCH = str(int(datetime(2026, 12, 1, tzinfo=timezone.utc).timestamp()))


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run_logged(args, cwd, log, env=None):
    with log.open('wb') as stream:
        subprocess.run(args, cwd=cwd, env=env, stdout=stream,
                       stderr=subprocess.STDOUT, check=True)


def verify_checksums():
    rows = (ROOT / 'SHA256SUMS').read_text(encoding='utf-8').splitlines()
    for row in rows:
        digest, name = row.split('  ', 1)
        path = (ROOT / name).resolve()
        if not path.is_relative_to(ROOT) or sha256(path) != digest:
            raise ValueError(f'SHA-256 mismatch: {name}')
    return len(rows)


def dependency_pins(project):
    packages = json.loads((project / 'lake-manifest.json').read_text(encoding='utf-8'))['packages']
    checked = {}
    for entry in packages:
        cwd = project / '.lake' / 'packages' / entry['name']
        rev = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=cwd, text=True).strip()
        changes = subprocess.check_output(['git', 'status', '--porcelain', '--untracked-files=no'],
                                          cwd=cwd, text=True).strip()
        if rev != entry['rev'] or changes:
            raise ValueError(f"Unpinned or modified dependency: {entry['name']}")
        checked[entry['name']] = rev
    return checked


def verify_lean(workspace, output, dependency_cache):
    project = workspace / 'lean'
    shutil.copytree(ROOT / 'code', project, ignore=shutil.ignore_patterns('.git', '.lake'))
    if dependency_cache:
        shutil.copytree(dependency_cache, project / '.lake' / 'packages', symlinks=True)
    assert not (project / '.lake' / 'build').exists()
    run_logged(['lake', '--no-cache', 'build'], project, output / 'lean-build.log')
    run_logged(['lake', 'env', 'lean', '--version'], project, output / 'lean-version.log')
    for check in ['CheckStatements', 'CheckEnvironment', 'CheckBridges']:
        run_logged(['lake', 'env', 'lean', f'tools/{check}.lean'],
                   project, output / f'{check}.log')
    return {'empty_project_cache': True, 'pinned_dependencies': dependency_pins(project)}


def verify_paper(workspace, output):
    project = workspace / 'paper'
    project.mkdir()
    for path in (ROOT / 'paper').iterdir():
        if path.suffix in {'.tex', '.bib', '.bst'}:
            shutil.copy2(path, project / path.name)
    env = dict(os.environ, SOURCE_DATE_EPOCH=EPOCH, FORCE_SOURCE_DATE='1')
    latex = ['pdflatex', '-interaction=nonstopmode', '-halt-on-error',
             '-file-line-error', '-no-shell-escape', 'main.tex']
    for index, command in enumerate([latex, ['bibtex', 'main'], latex, latex], start=1):
        run_logged(command, project, output / f'paper-pass-{index}.log', env)
    final = (project / 'main.log').read_text(encoding='utf-8', errors='replace')
    if any(word in final for word in ['Overfull', 'undefined references', 'undefined on input']):
        raise ValueError('Paper build contains layout or reference warnings')
    if (project / 'main.bbl').read_bytes() != (ROOT / 'paper/main.bbl').read_bytes():
        raise ValueError('Regenerated bibliography differs')
    rebuilt = output / 'rebuilt-paper.pdf'
    shutil.copy2(project / 'main.pdf', rebuilt)
    result = {'bbl_identical': True, 'rebuilt_pdf_sha256': sha256(rebuilt),
              'pdf_byte_identical': sha256(rebuilt) == sha256(ROOT / 'paper/main.pdf')}
    if shutil.which('pdftotext'):
        for path, name in [(ROOT / 'paper/main.pdf', 'archive'), (rebuilt, 'rebuilt')]:
            subprocess.run(['pdftotext', '-layout', str(path), str(output / f'{name}-paper.txt')],
                           check=True)
        a = (output / 'archive-paper.txt').read_text(encoding='utf-8')
        b = (output / 'rebuilt-paper.txt').read_text(encoding='utf-8')
        if a != b:
            raise ValueError('PDF layout text differs')
        result['layout_text_identical'] = True
        result['pages'] = a.count('\f')
    if shutil.which('pdftoppm'):
        renders = {}
        for path, name in [(ROOT / 'paper/main.pdf', 'archive'), (rebuilt, 'rebuilt')]:
            subprocess.run(['pdftoppm', '-png', '-r', '60', str(path),
                            str(project / name)], check=True)
            renders[name] = [sha256(page) for page in sorted(project.glob(f'{name}-*.png'))]
        if not renders['archive'] or renders['archive'] != renders['rebuilt']:
            raise ValueError('PDF raster comparison differs at 60 dpi')
        result['raster_identical_at_60_dpi'] = True
    return result


def verify_replay(output):
    new = output / 'replay-results.json'
    run_logged([sys.executable, str(ROOT / 'examples/replay.py'), '--output', str(new)],
               ROOT, output / 'replay.log')
    data = json.loads(new.read_text(encoding='utf-8'))
    reference = json.loads((ROOT / 'examples/replay-results.json').read_text(encoding='utf-8'))
    if data != reference:
        raise ValueError('Finite replay differs from bundled result')
    return data['counts']


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for component in ['checksums', 'lean', 'paper', 'replay']:
        parser.add_argument('--' + component, action='store_true')
    parser.add_argument('--output-dir', type=Path, default=Path('wavl-verification'))
    parser.add_argument('--dependency-cache', type=Path)
    args = parser.parse_args()
    if not any([args.checksums, args.lean, args.paper, args.replay]):
        parser.error('Select at least one check')
    result = {}
    if args.checksums:
        result['checksum_entries'] = verify_checksums()
    output = args.output_dir.resolve()
    if args.lean or args.paper or args.replay:
        output.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(prefix='wavl-verify-') as directory:
            workspace = Path(directory)
            if args.lean:
                result['lean'] = verify_lean(workspace, output, args.dependency_cache)
            if args.paper:
                result['paper'] = verify_paper(workspace, output)
            if args.replay:
                result['replay'] = verify_replay(output)
        (output / 'result.json').write_text(json.dumps(result, indent=2) + '\n', encoding='utf-8')
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
