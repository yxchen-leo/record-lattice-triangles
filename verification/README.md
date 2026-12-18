# What was checked

Repository release v1.0.1 retains the paper, computation and Lean sources from v1.0.0. The logs refer to those unchanged sources. The accompanying
[manifest](manifest.json) gives the scope, tool versions and input digests.
[Provenance](provenance.json) records the problem sources and the specific
upstream Lean files adapted here.

* [Computations](computations.log) covers the full second pass, both C programs,
  the direct comparisons, primality and divisor calculations, the regenerated
  tree comparison and the 666-row table. The 528 rational samples in the log
  are supplementary checks. The uniform corner estimate has its proof in
  Section 7.
* [Lean](lean.log) records compilation, declared axiom sets, six theorem-type
  matches, and fresh kernel replay of the solution. Three hypotheses in
  `conditionalRecords` remain to be formalized. The ledger of proved results
  in [formalization.yaml](../formalization.yaml) counts placeholders within
  the solution closure. The specification file is separate.
* [Paper](paper.log) records the independent build and PDF comparison with
  the checked manuscript. Typesetting and layout checks have no bearing on
  mathematical correctness.

The [SHA-256 list](SHA256SUMS) covers tracked files except itself. From the
repository root, use `python3 -B scripts/verify_release.py` or, with GNU
coreutils, `sha256sum -c verification/SHA256SUMS`. For a full rerun, see
[reproduction](../docs/reproduction.md).
