# Verification record

Version 1.1.0 · [Manifest](manifest.json) · [SHA-256 inventory](SHA256SUMS) · [How to reproduce the checks](../docs/reproducibility.md)

| Check | Result |
| --- | --- |
| [Fresh build](lean.log) | 23 modules built from the pinned Lean and Mathlib sources with cached dependencies |
| Axiom audit | 196 declarations, each using only `Classical.choice`, `Quot.sound` and `propext` |
| Independent comparison | `Lake.Check` matched the 31 selected statements and their referenced definitions |
| Kernel replay | `leanchecker --from-export` accepted the solution with all audited declarations and their dependencies |
| [Integer calculations](computations.log) | Two C sieves, two Python checks, the divisor trees, the rotated boxes and a full determinant recount agree with the reported values |
| [Manuscript](paper.log) | Tectonic compiled the manuscript from source and again from a fresh extraction |
| [Margins](../scripts/check_pdf.py) | All 17 pages passed the one-inch check, including running heads and page numbers |

The separate `Challenge.lean` file contains 31 deliberate placeholders. The solution imports none of them. The comparison used the public Lake libraries and Lean kernel on Windows. The optional Linux comparator has its own CI output. The [theorem map](../docs/theorem-map.md) describes the relation of the formal statements to the mathematics in the paper.

Run `python scripts/verify_release.py` to check the file inventory. The manifest covers the source files, PDF and logs. The checksum list also covers the manifest and excludes itself. Checksums establish file identity. They make no claim about mathematical novelty or peer review.

## Two source archives

The release attachment `paper-source.zip` contains the TeX sources for the article. Its digest is `bbf7f30154e1fa08b157fd4097d6a87a381db8ae4a41c362cf416ed243622a4c`.

Running `python scripts/package_arxiv.py --test` also includes the Lean library, verification scripts and the C and Python programs with the 666-row table. The resulting `RecordLatticeTriangles-arXiv.zip` has 61 files. Its SHA-256 is `4ac4474f95b66f67579e8820739e622b81d14393ac504036613273c2fab3544f`.
