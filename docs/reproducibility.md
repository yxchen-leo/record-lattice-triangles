# Reproducing the checks

Start at the root of a checkout of this revision. Use Python 3.10 or later, without optimization, a C11 compiler and Git. Building the paper needs Tectonic or XeLaTeX, with amsart, TikZ, microtype and the packages in [macros.tex](../paper/macros.tex). Initial dependency installation can require network access. Both C sieves run within 512 MiB of array storage. Allow additional memory and disk for the mathlib cache, fresh Lean build, two proof exports and kernel replay.

## Lean

The [manifest](../lean/lake-manifest.json) locks the revisions. Use elan for Lean 4.35.0 and install the pinned dependencies. Keep the checkout of each dependency unmodified.

~~~sh
cd lean
lake exe cache get
lake build Challenge Solution Audit
lake env lean -j1 -DElab.async=false ../scripts/CheckSieve.lean
cd ..
python -B scripts/check_lean.py
~~~

[CheckSieve](../scripts/CheckSieve.lean) uses 18 regression tests to check the endpoints, introduce invalid factors and table entries, and distinguish equality from strict inequality at both close comparisons. These tests sit outside the proof dependencies.

The last command builds the 127 project modules in temporary storage and checks all 870 axiom reports. Only Classical.choice, Quot.sound and propext are allowed. It exports the question and answer closures separately, compares the 95 declarations with Lake.Check and replays the solution with leanchecker in an empty environment. The standalone tool [CheckTypes.lean](../scripts/CheckTypes.lean) runs outside the proof project. On Linux with bubblewrap and user namespaces available, add the optional flag below.

~~~sh
python -B scripts/check_lean.py --lake-comparator
~~~

For an existing mathlib checkout, use `--mathlib PATH` with the nested packages in its .lake/packages directory. The PATH must contain the exact build in the manifest. To select a parent directory for temporary files, use `--temp-dir PATH`.

Use `--keep-build NEW_PATH` to retain the fresh objects and both exports. The path must not already exist. The checker verifies the module headers, import order, library roots, theorem inventory and dependency revisions before exporting. It compares a digest of every project input before and after the run. No project object is taken from the working checkout.

## Computations and manuscript

~~~sh
python -B scripts/verify_all.py --quick
python -B scripts/check_computations.py --second-pass
python -B scripts/build_paper.py --engine tectonic
python -B scripts/package_arxiv.py --test --engine tectonic
~~~

The quick option checks the manifest and hashes, C programs, partial Python replay, regenerated interval tables, tree sources, first 666 positive counts by rotations and direct examples. It recreates the archive without compiling the paper or Lean project. The second command adds the remaining independent computations in [the program guide](../computations/README.md). No downloaded OEIS data enters the proof.

The paper build writes `build/RecordLatticeTriangles.pdf`. The archive includes the TeX sources and ancillary programs. The test extracts these into fresh storage and retypesets the paper. For XeLaTeX substitute `--engine xelatex`. For a cached Tectonic installation append `--cached` to use local resources only.

## Full run

With the pinned Lean dependencies ready, use the following command.

~~~sh
python -B scripts/verify_all.py
~~~

On Windows with clang supplied by Lean, one can use the following PowerShell commands.

~~~powershell
Push-Location lean
$prefix = lean --print-prefix
Pop-Location
python -B scripts/verify_all.py --lean-llvm "$prefix"
~~~

Use `--paper-only` to omit the Lean build, or `--worktree` to test local changes without requiring the hashes of an unchanged release. For a separate page-margin check of the published PDF, run `python -B scripts/check_pdf.py` with Poppler available.

[Verification logs](../verification/README.md) · [Workflow](../.github/workflows/verify.yml)
