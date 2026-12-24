"""Recreate the checkable data of the finite sieve for A372916.

Input is the output of three_polygons.c compiled with -DSIEVE_RECORDS.
The Lean proof independently checks each table entry and the complete
chain of intervals, including their two endpoints. No generator, external
file, cached proof or executable is imported by that proof.
"""
from __future__ import annotations

import argparse
from itertools import accumulate
from math import gcd, isqrt
from pathlib import Path
import re
import sys


ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
SMALL = 1024
LIMIT = 5_000_000
AXES = {1: (1, 0), 5: (2, 1), 13: (3, 2)}
ERROR = {1: 18, 5: 20, 13: 30}


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def directions(a, b):
    """Enumerate the positive half-open quadrant by gcd, independently of inversion."""
    shell = [0] * (SMALL + 1)
    for x in range(1, SMALL // a + 1):
        for y in range(SMALL // a + 1):
            radius = max(a*x + b*y, b*x + a*y)
            if radius > SMALL:
                break
            if gcd(x, y) == 1:
                shell[radius] += 1
    return list(accumulate(shell))


def packed(values):
    require(len(values) == SMALL + 1 and all(0 <= n < 2**24 for n in values),
            "Invalid direction table")
    return hex(sum(n << (24*i) for i, n in enumerate(values)))


def divisors(n):
    for d in range(1, isqrt(n) + 1):
        if n % d == 0:
            yield d
            if d*d < n:
                yield n // d


def bound(p, n, tables, upper):
    if n <= SMALL:
        return tables[p][n]
    a, b = AXES[p]
    correction = 1000 * ERROR[p] * n
    numerator = 609*n*n + correction if upper else 607*n*n - correction
    return max(0, numerator) // (1000*a*(a+b))


def threshold(m, tables):
    def polygon(p, upper):
        return sum(g * bound(p, m//g, tables, upper) for g in divisors(2*m//p))

    d = 5 if m % 5 == 0 else 13 if m % 13 == 0 else 1
    sub = 0 if d == 1 else polygon(d, True)
    return polygon(1, False) - sub - sum(divisors(2*m))


def intervals(output, tables):
    candidates = [int(m) for m in re.findall(r"^candidate ([0-9]+)$", output, re.M)]
    require(len(candidates) == 558 and candidates == sorted(set(candidates)) and
            all(6 <= m <= LIMIT and m % 6 == 0 for m in candidates),
            "Expected 558 ordered candidates from three_polygons.c -DSIEVE_RECORDS")
    selected = []
    best = 0
    for m in candidates:
        level = threshold(m, tables)
        if level > best:
            best = level
            if m >= 96:
                selected.append((m, level))
    require(len(selected) == 535 and selected[0][0] == 96 and selected[-1][0] < LIMIT,
            "Unexpected interval bounds")
    return [(m, b, level) for (m, level), (b, _) in
            zip(selected, selected[1:] + [(LIMIT, 0)])]


def interval_modules(rows):
    """Build independently checked, adjoining open-left intervals."""
    count = 56
    files = {}
    names = []
    for r in range(0, len(rows), count):
        chunk = rows[r:r+count]
        title = f"SieveBlock{r//count:02}"
        name = f"block{r//count:02}"
        names.append(name)
        lines = ["module", "", "public import SieveChain", "",
                 f"/-! # Kernel check for the interval ({chunk[0][0]}, {chunk[-1][1]}]",
                 "", "Regenerate with scripts/sieve_intervals.py. Each pair is a right endpoint",
                 "and the score threshold supplied by the previous endpoint.", "-/", "",
                 "namespace LatticeTriangles.Sieve", "",
                 "set_option maxHeartbeats 8000000", "set_option maxRecDepth 4096", ""]
        steps = []
        for off in range(0, len(chunk), 4):
            group = chunk[off:off+4]
            start, stop = group[0][0], group[-1][1]
            label = "from" + str(start)
            steps.append(label)
            lines.extend([f"private theorem {label} : Covers {start} {stop} :=",
                          "  chain_sound ["])
            for i, (_, b, level) in enumerate(group):
                sep = "," if i+1 < len(group) else "] (by decide +kernel)"
                lines.append(f"    ({b}, {level}){sep}")
            lines.append("")
        lines.extend([f"public theorem {name} : Covers {chunk[0][0]} {chunk[-1][1]} :=",
                      f"  {steps[0]}"])
        lines.extend(f"    |>.trans {step}" for step in steps[1:])
        lines.extend(["", "end LatticeTriangles.Sieve", ""])
        files[title] = "\n".join(lines)
    return files, names


def compare(file, expected, write):
    if write:
        file.write_text(expected, encoding="utf-8", newline="\n")
    require(file.read_text("utf-8") == expected, f"Generated data differ in {file.name}")


def verify(output, write=False):
    tables = {p: directions(*axes) for p, axes in AXES.items()}
    base = LEAN / "DirectionTable.lean"
    text = base.read_text("utf-8")
    for p, values in tables.items():
        prefix = f"def bits{p} : ℕ := "
        text, count = re.subn(r"^" + re.escape(prefix) + r"0x[0-9a-f]+$",
                              prefix + packed(values), text, flags=re.M)
        require(count == 1, f"Missing slot table {p}")
    rows = intervals(output, tables)
    files, _ = interval_modules(rows)
    require({path.stem for path in LEAN.glob("SieveBlock*.lean")} <= files.keys(),
            "Unexpected interval block")
    compare(base, text, write)
    for title, source in files.items():
        compare(LEAN / (title + ".lean"), source, write)
    print(f"PASS {sum(map(len, tables.values()))} direction values, "
          f"{len(rows)} intervals in {len(files)} Lean files", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("records", help="C output file, or - for standard input")
    parser.add_argument("--write", action="store_true",
                        help="Replace the packed data and interval files")
    args = parser.parse_args()
    output = sys.stdin.read() if args.records == "-" else Path(args.records).read_text("ascii")
    verify(output, args.write)
