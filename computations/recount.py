"""Recount every positive row by determinant rays and check its symmetry data."""
from csv import DictReader
from pathlib import Path

from small_cases import signatures


def main():
    records = [0]
    best = 0
    data = Path(__file__).with_name("counts-1-666.csv")
    with data.open(encoding="utf-8", newline="") as source:
        rows = list(DictReader(source))
    if len(rows) != 666 or signatures(0):
        raise AssertionError("Expected T(0) = 0 and 666 positive indices")
    for i, row in enumerate(rows, 1):
        triangles = signatures(i)
        total = len(triangles)
        iso = sum(x == y or y == z for x, y, z in triangles)
        observed = (i, iso, 2*total-iso, total)
        expected = tuple(int(row[k]) for k in ("n", "isosceles", "oriented", "classes"))
        if observed != expected:
            raise AssertionError((observed, expected))
        if total > best:
            records.append(i)
            best = total
        del triangles
    if len(records) != 72 or records[31:33] != [105, 108]:
        raise AssertionError(records)
    print("Determinant rays agree on all 666 rows for isosceles, oriented and total counts")
    print("Records through 666 including zero", len(records))


if __name__ == "__main__":
    main()
