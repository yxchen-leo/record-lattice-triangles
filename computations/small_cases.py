"""Enumerate small squares directly by their corner-normalized triangles.

The stored records and exceptional comparisons are assertions to be tested.
No OEIS table or online data is needed. Standard Python 3.10 or later.
"""
from math import gcd


def signatures(n):
    result = set()
    for p in range(1, n+1):
        for q in range(n+1):
            g = gcd(p, q)
            if (2*n) % g:
                continue
            u, v, d = p//g, q//g, 2*n//g
            x = 0 if u == 1 else (-d * pow(v, -1, u)) % u
            y = (q*x + 2*n)//p
            while x <= n and y <= n:
                if p*y - q*x != 2*n:
                    raise AssertionError((p, q, x, y))
                r = (p*p + q*q, x*x + y*y, (x-p)**2 + (y-q)**2)
                result.add(tuple(sorted(r)))
                x += u
                y += v
    return result


def count(n):
    return len(signatures(n))


EXPECTED_RECORDS = [
    0, 2, 3, 4, 5, 6, 8, 9, 10, 12, 14, 15, 16, 18, 21, 24,
    27, 28, 30, 33, 36, 42, 48, 54, 60, 63, 66, 72, 84, 90, 96, 105
]

# n, comparison m, T(n), T(m)
CASES = [(117, 108, 9144, 9966), (189, 180, 27731, 27892),
         (315, 312, 77727, 77845), (567, 540, 251044, 256098)]


def main():
    best = -1
    records = []
    for n in range(106):
        c = count(n)
        if c > best:
            best = c
            records.append(n)
    if records != EXPECTED_RECORDS:
        raise AssertionError(records)
    print('Records through 105:', len(records), records)
    for n, m, tn, tm in CASES:
        a, b = count(n), count(m)
        if not (n % 6 and m % 6 == 0 and 0 < m < n and a == tn < tm == b):
            raise AssertionError((n, m, a, b))
        print(f'n={n} m={m} T(n)={a} T(m)={b} difference={b-a}')


if __name__ == '__main__':
    main()
