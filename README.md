# Exact Reachability and Worst-Case Shortest Update Distance in Weak AVL Trees

Version 0.1.0. Formalization and reproduction artifact for WAVL construction and shortest update distance.

Every legal finite rational-key WAVL state is reachable by rotation-free bottom-up updates. The worst shortest update distance is Θ((n+1)^(2 log₂ φ)) in both the restricted model and the full basic HST model. The artifact also gives the exact operation count and live-node peak of the original construction and their sharp worst-case asymptotics.

- [Reproduction guide](REPRODUCE.md)
- [Manuscript theorem to Lean index](THEOREMS.md)
- [Source provenance](PROVENANCE.md) and [verification](VERIFICATION.md)
- [License scope](LICENSING.md) and [third-party dependencies](THIRD_PARTY.md)
- [Manuscript PDF](paper/main.pdf)
- [LaTeX manuscript sources](paper/main.tex)

The proof project is under code/. The independent finite replay is under examples/.

[Zenodo version DOI](https://doi.org/10.5281/zenodo.24968579)
