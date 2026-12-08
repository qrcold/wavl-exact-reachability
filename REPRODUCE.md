# Reproduction

Use Lean `4.34.0` and its Lake, Git, Python 3.10 or later, and a TeX Live installation with pdfLaTeX, BibTeX, and Poppler for PDF diagnostics. The build and replay scripts are platform-independent. The recorded Lean verification used Linux in WSL.

## Verify an unpacked candidate

Run from the unpacked directory.

```sh
python3 tools/verify.py --checksums
python3 tools/verify.py --lean --paper --replay --output-dir ../wavl-verification
```

The verifier copies the input files into independent temporary workspaces. It starts the Lean project without its own build artifacts and uses the bundled manifest. On a fresh machine, dependency acquisition needs access to the upstream repositories and may take time. A directory containing the nine pinned Lake package checkouts can be supplied by `--dependency-cache ../pinned-lake-packages`. Cached dependency objects are allowed. The project modules themselves are rebuilt. The script checks that the dependency Git heads match the manifest and that tracked source files are clean.

To run the components manually, use `lake --no-cache build` in `code/`. Then run `lake env lean tools/CheckStatements.lean`, `lake env lean tools/CheckEnvironment.lean`, and `lake env lean tools/CheckBridges.lean`. The environment check reports every declaration found in the project namespaces and rejects an unexpected axiom. The bridge check verifies two auxiliary statements about actual runs and peak counts. To repeat finite replay, run `python3 examples/replay.py --output ../wavl-replay.json` from the candidate root.

For a standalone paper build, open `paper/` and run pdfLaTeX, BibTeX, and pdfLaTeX twice again on `main`. The verifier uses these four passes in a fresh directory and compares the regenerated bibliography. It also compares extracted layout text when Poppler is installed. With the exact recorded TeX engine and fixed timestamp, the packager additionally records the PDF and raster digests.

The paper, proof project, and replay have independent entry points. Numerical replay verifies finite samples, while Lean verifies the quantified results.
