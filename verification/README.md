# Verification record

Version 1.3.0 · [Manifest](manifest.json) · [SHA-256 inventory](SHA256SUMS) · [How to reproduce the checks](../docs/reproducibility.md)

| Check | Result |
| --- | --- |
| [Fresh build](lean.log) | 137 modules built from the pinned Lean and Mathlib sources with cached dependencies |
| Axiom audit | 978 declarations, with dependencies restricted to `Classical.choice`, `Quot.sound` and `propext` |
| Independent comparison | `Lake.Check` matched the 129 selected statements and their referenced definitions |
| Cross-build comparison | The direct and Lake builds agree on all 978 theorem types and the definitions used in them. Each solution export is replayed separately. |
| [Comparator regression tests](../scripts/check_comparator_controls.py) | The unmodified sample matched and the comparator rejected all five changed inputs at the expected declarations, including two changes inside definitions |
| Kernel replay | `leanchecker --from-export` accepted the solution with all audited declarations and their dependencies |
| [Integer calculations](computations.log) | The two- and three-polygon sieves, both corrections, 3,075 direction values, 535 witness intervals and two Python sieves through 5,000,000 reproduce the stated values |
| [Enumeration](enumeration.log) | The full six-column Lean and Python counts agree through 666. All signature sets agree through 666 (59,089,768 indexed signatures) and the grid search through 8 gives exactly the same triples |
| [Enumeration regression tests](../scripts/test_enumeration.py) | 11 tests cover initial cases, order independence, malformed and missing blocks, same-size signature changes, divisor selection and all six columns |
| [Source index](../docs/lean-declarations.csv) | All 129 statement locations, 978 proof locations and 399 annotated proof links agree with the sources |
| [Sieve regression tests](../scripts/CheckSieve.lean) | 18 checks cover the endpoints, invalid factorizations, deliberately altered table values and the strict cutoffs at 189 and 315 |
| [Manuscript](paper.log) | Tectonic compiled the manuscript from source, from the TeX-only ZIP and from the archive with ancillary software |
| [Margins](../scripts/check_pdf.py) | All 19 pages passed the one-inch check, including running heads and page numbers |

The separate `Challenge.lean` file contains 129 deliberate placeholders. The solution imports none of them. The comparison used the public Lake libraries and Lean kernel on Windows. A comparison between builds of the same source verifies consistency. The independent statement count remains 129. The optional Linux comparator has its own CI output. The [theorem map](../docs/theorem-map.md) describes the relation of the formal statements to the mathematics in the paper.

Run `python scripts/verify_release.py` to check the file inventory. The manifest covers the source files, PDF and logs. The checksum list also covers the manifest and excludes itself. Checksums establish file identity. They make no claim about mathematical novelty or peer review.

## What is checked

The statement for the grid, its sequence form and the strict comparison in [RecordTheorem](../lean/RecordTheorem.lean) are unconditional. The main inputs for the earlier reduction are `geometry`, `finite_sieve`, `uniform_estimate` and `arithmetic`. The external computations do not provide a mathematical hypothesis to the kernel. [Section 7](../paper/sections/07-divisibility.tex) is formalized through the corner area gain, the uniform least common multiple, the logarithmic power and fixed-divisor consequences, the indexed result and the quantitative density bound. See the [full proof guide](../docs/lean-bridge.md).

The Lean enumeration proves equality of signature sets at every index and all six mathematical fields at positive indices. The modular inverse assumption in the general form is proved for the chosen implementation. The executable and the external programs are then tested on the indicated finite ranges. Text output, external language semantics and the compiled runtime are outside the formal proof.

## Source archive

`python -B scripts/package_arxiv.py --paper-only --test` recreates and tests the TeX-only release asset. Omitting `--paper-only` recreates the ancillary archive and compiles a fresh extraction. The TeX sources are at the root. Its `anc/` directory contains the Lean project and the C and Python checks, including the program that regenerates the interval files. See [the program guide](../computations/README.md) and [the manifest](manifest.json) for reproduction details. The hash refers to the exact source archive built for this revision. The packager rejects carriage returns in Lean files so that Git line-ending conversion cannot invalidate the recorded hash.
