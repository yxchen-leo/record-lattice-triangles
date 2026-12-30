"""Reconstruct all six columns from determinant rays and a direct divisor sum."""
from csv import reader
from math import isqrt
from pathlib import Path

from small_cases import EXPECTED_RECORDS, signatures

FIELDS = ("n", "marked", "h", "isosceles", "oriented", "classes")


def clean(g):
    """No prime factor of g is 1 modulo 4."""
    for p in range(2, isqrt(g) + 1):
        if g % p == 0:
            if p % 4 == 1:
                return False
            while g % p == 0:
                g //= p
    return g == 1 or g % 4 != 1


def lattice(n):
    """Evaluate H by its defining sum, independently of the split-factor code."""
    d = 2*n
    return sum(d//g for g in range(1, d+1) if not d % g and clean(g))


def row_of(n, triangles):
    total = len(triangles)
    iso = sum(a == b or b == c for a, b, c in triangles)
    oriented = 2*total-iso
    h = lattice(n)
    return n, oriented+h-1, h, iso, oriented, total


def reference():
    data = Path(__file__).with_name("counts-1-666.csv")
    with data.open(encoding="utf-8", newline="") as source:
        lines = reader(source, strict=True)
        if tuple(next(lines, ())) != FIELDS:
            raise ValueError("Unexpected count table header")
        rows = [tuple(map(int, row)) for row in lines]
    if any(len(row) != len(FIELDS) for row in rows):
        raise ValueError("Expected exactly six fields in each table row")
    if [row[0] for row in rows] != list(range(1, 667)):
        raise ValueError("Expected exactly the consecutive indices 1 through 666")
    return rows


def main():
    records = [0]
    best = 0
    if signatures(0):
        raise AssertionError("Expected T(0) = 0")
    for expected in reference():
        n = expected[0]
        observed = row_of(n, signatures(n))
        if observed != expected:
            raise AssertionError((observed, expected))
        if observed[-1] > best:
            records.append(n)
            best = observed[-1]
    if len(records) != 72 or records[:32] != EXPECTED_RECORDS or records[32] != 108:
        raise AssertionError(records)
    print("Determinant rays and direct H agree on all six columns for all 666 rows")
    print("Records through 666 including zero", len(records))


if __name__ == "__main__":
    main()
