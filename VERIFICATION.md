# Verification

The accepted baseline built with Lean 4.34.0 in a fresh WSL Ubuntu 24.04 project directory, with pinned dependency caches and no project objects. Lake completed 3,089 jobs. All 316 packaged project files match those checked bytes. The kernel scan covered 9,932 declarations, including 7,780 theorems. Its axiom union was propext, Classical.choice, and Quot.sound.

Independent replay reproduced the reference results for 10,328 ranked shapes of size 0 through 15, including both constructions and 959,406 calls to the complete update model.

- [Statement types](verification/CheckStatements.log)
- [Kernel axiom summary](verification/kernel-summary.json)
- [Dependency pins](verification/dependency-pins.log)
- [Frozen code digests](verification/final-code.sha256)

The final PDF and bibliography reproduce byte for byte in a fresh four-pass pdfLaTeX/BibTeX build. The typesetting comparison with rc2 checks all 21 pages.
