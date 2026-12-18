# Reproducing the checks

Use the root of a checkout of `v1.0.0`. The commands use Python 3.10 or
newer with its standard library. Keep assertions enabled. The programs
make no network requests. Installing dependencies can require network
access. Allow enough memory for the C sieves (under 512 MiB of sieve
arrays at the stated cutoff) and considerably more for the Lean replay.
The build products go under `build/` or into temporary directories.

## Integer checks

With a standard C11 compiler such as GCC or Clang, run

```sh
python3 -B scripts/verify_all.py --quick
python3 -B scripts/check_computations.py --second-pass
```

The first command checks all recorded hashes, the PDF envelope, the TeX
input list, the Lean inventory, both C sieves at 5,000,000, the initial
and exceptional counts, exact estimates, generated divisor trees, the
666-row table, a Python sieve through 20,000 and the TeX archive. The
second reruns the calculations with the independent Python sieve extended
to 5,000,000. It uses totients, the complementary divisor and another
method to count primitive points in the second polygon.

The compiler can be selected with `CC`. For the Windows x86-64 Lean
distribution with Clang and LLD, give its root to `--lean-llvm`. For example,
in PowerShell with the pinned toolchain installed,

```powershell
Push-Location lean
$leanRoot = (lean --print-prefix).Trim()
Pop-Location
python -B scripts/verify_all.py --quick --lean-llvm $leanRoot
python -B scripts/check_computations.py --second-pass --lean-llvm $leanRoot
```

The Windows option selects the bundled compiler and minimal C declarations
for the same integer programs. The ordinary builds use the standard headers.

| Program | Check |
| --- | --- |
| [small_cases.py](../computations/small_cases.py) | All records through 105 and the four direct comparisons |
| [range.c](../computations/range.c) | Finite comparison in Section 6 |
| [independent.py](../computations/independent.py) | Second implementation of that comparison |
| [three_polygons.c](../computations/three_polygons.c) | Alternative finite assertion H2 from RangeSpec |
| [divisor_test.py](../computations/divisor_test.py) | All 805 visited nodes in the small-prime argument |
| [generate_trees.py](../computations/generate_trees.py) | Compares the Lean data with regenerated trees |
| [constants.py](../computations/constants.py) | Rational checks of inequalities and additional test cases |
| [lattice_count.py](../computations/lattice_count.py) | Counts via the exact rotated-square formula and the isosceles test |

The six columns of [counts-1-666.csv](../computations/counts-1-666.csv) give
$n$, $M$, $H$, $I$, the oriented count and $T$, respectively. The paper
uses the general counting identity from $n=3$. Values at 1 and 2 can
also be checked directly. To perform the optional external comparison,
save the [A372915 table](https://oeis.org/A372915/b372915.txt) separately
and run the following with the path to the saved file.

```sh
python3 -B computations/lattice_count.py 666 --bfile /path/to/b372915.txt
```

## Lean

The toolchain is Lean 4.33.1. The [Lake manifest](../lean/lake-manifest.json)
pins Mathlib and dependencies. With Git and elan available, obtain the
pinned libraries and their compiled files.

```sh
cd lean
lake exe cache get
cd ..
python3 -B scripts/check_lean.py
```

The checker runs Lean from the `lean/` directory. For an existing cache
supply `--mathlib` with the Mathlib checkout, `--packages` with the parent
directory of its dependency checkouts, and `--lean-bin` with the toolchain
binary directory. Use `--tmp` for an existing parent of the fresh build.
All package revisions are checked against the manifest. No project
compiled files are required.

The driver builds the 21 configured modules in order. It inspects 19 axiom
lists and compares six theorem types in separate environments. Finally
it calls `leanchecker -v --fresh Audit`. The independent specification
file `Challenge.lean` contains six intentional placeholders and is
outside the replayed solution closure. The [scope](lean-bridge.md)
includes the three remaining premises of the conditional implication.

## Paper and complete run

Use Tectonic or XeLaTeX with a TeX distribution providing the AMS packages,
TikZ and the packages listed in [macros.tex](../paper/macros.tex).

```sh
python3 -B scripts/build_paper.py
python3 -B scripts/package_arxiv.py
```

Tectonic can use `--cached` once all inputs are available. The outputs
are `build/RecordLatticeTriangles.pdf` and `build/paper-source.zip`.
The archive contains only the TeX sources including the figure. The
packaging script performs no submission. Different TeX installations may
give bytewise differences. The tracked PDF remains unchanged.

To run the full sequence with dependencies installed, use

```sh
python3 -B scripts/verify_all.py
```

The combined driver accepts the same Lean directory options, `--cached`
and `--lean-llvm`. GitHub Actions runs the quick command only.
