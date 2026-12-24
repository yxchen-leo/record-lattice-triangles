# Verification record

Version 1.2.0 · [Manifest](manifest.json) · [SHA-256 inventory](SHA256SUMS) · [How to reproduce the checks](../docs/reproducibility.md)

| Check | Result |
| --- | --- |
| [Fresh build](lean.log) | 127 modules built from the pinned Lean and Mathlib sources with cached dependencies |
| Axiom audit | 870 declarations, each using only `Classical.choice`, `Quot.sound` and `propext` |
| Independent comparison | `Lake.Check` matched the 95 selected statements and their referenced definitions |
| Kernel replay | `leanchecker --from-export` accepted the solution with all audited declarations and their dependencies |
| [Integer calculations](computations.log) | The two- and three-polygon sieves, both corrections, 3,075 direction values, 535 witness intervals and 666 determinant counts reproduce the stated values |
| [Sieve regression tests](../scripts/CheckSieve.lean) | 18 checks cover the endpoints, invalid factorizations, deliberately altered table values and the strict cutoffs at 189 and 315 |
| [Manuscript](paper.log) | Tectonic compiled the manuscript from source and again from a fresh extraction |
| [Margins](../scripts/check_pdf.py) | All 19 pages passed the one-inch check, including running heads and page numbers |

The separate `Challenge.lean` file contains 95 deliberate placeholders. The solution imports none of them. The comparison used the public Lake libraries and Lean kernel on Windows. The optional Linux comparator has its own CI output. The [theorem map](../docs/theorem-map.md) describes the relation of the formal statements to the mathematics in the paper.

Run `python scripts/verify_release.py` to check the file inventory. The manifest covers the source files, PDF and logs. The checksum list also covers the manifest and excludes itself. Checksums establish file identity. They make no claim about mathematical novelty or peer review.

## What is checked

The statement for the grid, its sequence form and the strict comparison in [RecordTheorem](../lean/RecordTheorem.lean) are unconditional. The main inputs for the earlier reduction are `geometry`, `finite_sieve`, `uniform_estimate` and `arithmetic`. The external computations do not provide a mathematical hypothesis to the kernel. Section 7 of the paper contains further results outside this formal proof.

## Source archive

`python -B scripts/package_arxiv.py --test` recreates the source archive and compiles a fresh extraction. The TeX sources are at the root. Its `anc/` directory contains the Lean project and the C and Python checks, including the program that regenerates the interval files. See [the program guide](../computations/README.md) and [the manifest](manifest.json) for reproduction details. The hash refers to the exact source archive built for this revision. The packager rejects carriage returns in Lean files so that Git line-ending conversion cannot invalidate the recorded hash.
