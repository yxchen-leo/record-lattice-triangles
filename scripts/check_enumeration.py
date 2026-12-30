"""Compare executable Lean rows and complete shape sets with independent enumerations."""
from __future__ import annotations

import argparse
import csv
import io
from collections.abc import Iterable
from itertools import combinations, product
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "computations"
sys.path.insert(0, str(SRC))

from recount import FIELDS, reference, row_of
from small_cases import signatures


def direct_grid(n: int) -> set[tuple[int, int, int]]:
    """No preferred corner, orientation, modular arithmetic or table lookup."""
    if n == 0:
        return set()
    found = set()
    for a, b, c in combinations(product(range(n+1), repeat=2), 3):
        det = (b[0]-a[0])*(c[1]-a[1]) - (b[1]-a[1])*(c[0]-a[0])
        if abs(det) == 2*n:
            sides = [(i[0]-j[0])**2+(i[1]-j[1])**2 for i, j in ((a,b), (b,c), (c,a))]
            found.add(tuple(sorted(sides)))
    return found


def check_shapes(text: str | Iterable[str], last: int) -> None:
    """Keep only the current block. The full range has over 59 million signatures."""
    if not 0 <= last <= 666:
        raise ValueError("Expected a last signature index between 0 and 666")
    table = reference()
    current = -1
    total = 0
    actual = set()

    def compare(n: int) -> None:
        expected = signatures(n)
        if actual != expected:
            raise ValueError(f"Different signature at {n}: {min(actual ^ expected)}")
        if n <= 8 and actual != direct_grid(n):
            raise ValueError(f"Direct grid differs at {n}")
        if n and row_of(n, actual) != table[n-1]:
            raise ValueError(f"Signature-derived row differs at {n}")

    for raw in text.splitlines() if isinstance(text, str) else text:
        line = raw.rstrip("\r\n")
        if line.endswith(":"):
            block = int(line[:-1])
            if block != current+1 or block > last:
                raise ValueError(f"Unexpected signature block {block}")
            if current >= 0:
                compare(current)
                total += len(actual)
                actual.clear()
                if last > 105 and block % 50 == 0:
                    print(f"Checked {block} signature sets ({total} classes)", flush=True)
            current = block
        else:
            shape = tuple(map(int, line.split(",")))
            if (current < 0 or len(shape) != 3 or shape[0] < 1
                    or tuple(sorted(shape)) != shape or shape in actual):
                raise ValueError(f"Duplicate or malformed signature at {current}: {line}")
            actual.add(shape)
    if current != last:
        raise ValueError("Incomplete signature enumeration")
    compare(last)
    total += len(actual)
    if total != sum(row[-1] for row in table[:last]):
        raise ValueError("Total across all signature blocks differs from the table")
    print(f"PASS full Lean and Python signature sets 0..{last}, "
          f"unreduced grids 0..{min(last, 8)}, {total} indexed signatures", flush=True)


def check_rows(text: str, last: int) -> None:
    lines = csv.reader(io.StringIO(text))
    if tuple(next(lines, ())) != FIELDS:
        raise ValueError("Unexpected Lean row header")
    actual = [tuple(map(int, row)) for row in lines]
    expected = reference()[:last]
    if not 1 <= last <= 666 or len(actual) != last:
        raise ValueError(f"Expected {last} positive Lean rows, found {len(actual)}")
    for i, (a, b) in enumerate(zip(actual, expected), 1):
        if a != b:
            raise ValueError(f"Lean row {i} differs: {a} instead of {b}")
    print(f"PASS all six Lean columns 1..{last}", flush=True)


def verify(command: list, env: dict | None, last: int, shapes: int) -> None:
    def run(*args: str) -> str:
        job = subprocess.run([*command, "--run", SRC / "Enumerate.lean", *args],
                             cwd=ROOT / "lean", env=env, text=True,
                             stdout=subprocess.PIPE, encoding="utf-8", check=True)
        return job.stdout

    # Process the unordered signatures as they arrive. Only the small CSV
    # result is read into a single string.
    cmd = [*command, "--run", SRC / "Enumerate.lean", "0", str(shapes), "shapes"]
    with subprocess.Popen(cmd, cwd=ROOT / "lean", env=env, text=True,
                          stdout=subprocess.PIPE, encoding="utf-8") as job:
        try:
            check_shapes(job.stdout, shapes)
        except BaseException:
            job.kill()
            raise
        if job.wait():
            raise subprocess.CalledProcessError(job.returncode, cmd)
    check_rows(run("1", str(last)), last)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--last", type=int, default=32, help="Last CSV row, up to 666")
    parser.add_argument("--shapes", type=int, default=32, help="Last full signature set, up to 666")
    args = parser.parse_args()
    if not 1 <= args.last <= 666 or not 0 <= args.shapes <= 666:
        parser.error("use 1..666 for rows and 0..666 for signatures")
    verify(["lake", "env", "lean"], None, args.last, args.shapes)
