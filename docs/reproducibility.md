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

The last command builds the 137 project modules in temporary storage and checks all 978 axiom reports. Only Classical.choice, Quot.sound and propext are allowed. It exports the question and answer closures separately, compares the 129 declarations with Lake.Check and replays the solution with leanchecker in an empty environment. [ExportNames.lean](../scripts/ExportNames.lean) passes one name per line to the pinned Lean exporter, avoiding command-line length limits on Windows. It uses the same exporter for both proof closures. The standalone tool [CheckTypes.lean](../scripts/CheckTypes.lean) runs outside the proof project. On Linux with bubblewrap and user namespaces available, add the optional flag below.

~~~sh
python -B scripts/check_lean.py --lake-comparator
~~~

For an existing Mathlib checkout, use `--mathlib PATH` with the nested packages in its .lake/packages directory. The PATH must contain the exact build in the manifest. To select a parent directory for temporary files, use `--temp-dir PATH`.

Use `--keep-build NEW_PATH` to retain the fresh objects and both exports. The path must not already exist. The checker verifies the module headers, import order, library roots, theorem inventory and dependency revisions before exporting. It compares a digest of every project input before and after the run. No project object is taken from the working checkout.

### Comparator regression tests

To check that a changed claim is detected, use a build you have just created yourself. The second command runs the checker compiled by the first. Use the same optional `--mathlib` argument in both commands.

~~~sh
python -B scripts/check_lean.py --keep-build build/triangle-check
python -B scripts/check_comparator_controls.py --build build/triangle-check
~~~

The [five controls](../scripts/check_comparator_controls.py) first verify the unmodified sample, then edit a temporary copy of the question. Three edits change the coefficient in Lemma 7.1, the open endpoint of the range of logarithmic powers, and inclusion of the upper endpoint in the count. The other two leave the theorem text intact and change the definition of the threshold or the order of two fields in a row. Each test requires rejection at the expected declaration. An unrelated compilation or comparison failure does not pass. The source files in the checkout are unchanged.

## Signature sets and six-column rows

The isolated check runs the new objects through [Enumerate.lean](../computations/Enumerate.lean) and [the independent Python checker](../scripts/check_enumeration.py) up to 32 by default. Use `--enumerate-through 666 --shapes-through 666` to repeat the extended comparison during the rebuild. To repeat only the execution checks with an existing Lake build, run

~~~sh
python -B scripts/check_enumeration.py --last 666 --shapes 666
~~~

The streaming comparison checks every sorted triple through 666, including the empty case at zero. It processes 59,089,768 indexed signatures without retaining the earlier grids. For a shorter run matching the CI sample use `--last 105 --shapes 105`. It also compares an unreduced grid search through 8. The complete run compares six fields at every positive index through 666. Large rows require constructing hundreds of thousands of signatures. See [the algorithm and its proof](../computations/README.md).

## Computations and manuscript

~~~sh
python -B scripts/verify_all.py --quick
python -B scripts/check_computations.py --second-pass
python -B scripts/build_paper.py --engine tectonic
python -B scripts/package_arxiv.py --test --engine tectonic
~~~

The quick option checks the manifest and hashes, C programs, partial Python replay, regenerated interval tables, tree sources, first 666 positive counts by rotations and direct examples. It checks the rebuilt hashes of both source archives without compiling the paper or Lean project. The second command adds the remaining independent computations in [the program guide](../computations/README.md). No downloaded OEIS data enters the proof.

The paper build writes `build/RecordLatticeTriangles.pdf`. The default `build/RecordLatticeTriangles-arXiv.zip` includes TeX and the ancillary software. Add `--paper-only` to `package_arxiv.py` for the release asset `build/paper-source.zip`, which contains just the 12 TeX files. The `--test` option typesets a new extraction. The full check builds the PDF from the source and from each of the two archives. For XeLaTeX substitute `--engine xelatex`. For a cached Tectonic installation append `--cached` to use local resources only.

## Full run

With the pinned Lean dependencies ready, use the following command.

~~~sh
python -B scripts/verify_all.py --enumerate-through 666 --shapes-through 666
~~~

On Windows with clang supplied by Lean, one can use the following PowerShell commands.

~~~powershell
Push-Location lean
$prefix = lean --print-prefix
Pop-Location
python -B scripts/verify_all.py --lean-llvm "$prefix" --keep-build build/isolated --enumerate-through 666 --shapes-through 666
~~~

Use `--paper-only` to omit the Lean build, or `--worktree` to test local changes without requiring the hashes of an unchanged release. The Windows example places Lean object files under the checkout to accommodate restricted system temporary directories. Choose another new directory for a repeated run. For a separate page-margin check of the published PDF, run `python -B scripts/check_pdf.py` with Poppler available.

## Source navigation

`python -B scripts/check_index.py` verifies the [CSV index](lean-declarations.csv) against the declarations and checks the annotated links in the [theorem map](theorem-map.md). When editing the proofs, use `--write` to regenerate the CSV, then update any reported links. The parser is specific to this project's source style. Only Lean and the comparator verify types and proof terms.

[Verification logs](../verification/README.md) · [Workflow](../.github/workflows/verify.yml)
