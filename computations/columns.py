"""Check the three-polygon sieve by summing column lengths and factoring on demand.

The C implementation counts shells and sieves every divisor sum. Here we
compute the square by totients, and the other polygons by grouping equal
quotients in the gcd recursion. Only candidates close to the best lower
bound require factorization. No printed output from the C program is read.
"""
from functools import cache
from math import gcd

from independent import factor, full_raw


def columns(k, t, a, b):
    """Sum floor((k-a*x)/b) for x = 1,...,t by residue classes."""
    total = 0
    for r in range(1, b+1):
        length = (t+b-r)//b
        total += length*((k-a*r)//b) - a*length*(length-1)//2
    return total


def all_points(k, u, v):
    """Column heights change rule at x=k/(u+v). Include the row y=0."""
    mid, last = k//(u+v), k//u
    return (last + columns(k, mid, v, u) + columns(k, last, u, v)
            - columns(k, mid, u, v))


@cache
def coprime_points(k, u, v):
    total = all_points(k, u, v)
    d = 2
    while d <= k:
        q = k//d
        end = k//q
        total -= (end-d+1)*coprime_points(q, u, v)
        d = end+1
    return total


def correction(n):
    if n % 5 == 0:
        u, v = 2, 1
    elif n % 13 == 0:
        u, v = 3, 2
    else:
        return 0
    ds = [1]
    for p, e in factor((2*n)//(u*u+v*v)):
        ds = [a*p**i for a in ds for i in range(e+1)]
    return sum(d*coprime_points(n//d, u, v) for d in ds)


def terms(n):
    """Return the split part, H(2n), tau(n²) and the norm divisor count."""
    split = h = tau = norms = 1
    for p, e in factor(2*n):
        if p % 4 == 1:
            split *= p**e
            h *= p**e
        else:
            h *= (p**(e+1)-1)//(p-1)
        e -= int(p == 2)
        tau *= 2*e+1
        norms *= e+1 if p % 4 == 3 else 2*e+1
    if not (0 < norms <= tau < 2*n <= h):
        raise AssertionError((n, tau, h))
    return split, h, tau, norms


def verify(limit):
    for u, v in [(2, 1), (3, 2)]:
        for k in range(101):
            direct = sum(gcd(x, y) == 1 and max(u*x+v*y, v*x+u*y) <= k
                         for x in range(1, k+1) for y in range(k+1))
            if direct != coprime_points(k, u, v):
                raise AssertionError((k, u, v))
    raw = full_raw(limit)
    for exact in (False, True):
        pass_over_range(raw, limit, exact)


def pass_over_range(raw, limit, exact):
    best = last = checked = changes = simple = 0
    gap = where = None
    for n in range(6, limit+1):
        # H >= 2n and tau(n^2) <= 2n-1 by pairing divisors around n.
        # Thus the raw count dominates the lower and upper bounds.
        if n % 6 == 0:
            if raw[n] <= best:
                continue
            split, h, _, norms = terms(n)
            if split not in {1, 5, 13}:
                continue
            value = max(0, raw[n]-correction(n))-h+(norms if exact else 1)
            if value > best:
                best, last = value, n
                changes += 1
        elif n >= 106:
            if not (0 < last < n and last % 6 == 0):
                raise AssertionError((n, last))
            checked += 1
            simple += raw[n] < best
            if gap is not None and best-raw[n] >= gap:
                continue
            _, h, tau, norms = terms(n)
            upper = max(0, raw[n]-correction(n))-h+(norms if exact else 1+tau)
            if upper >= best:
                raise AssertionError((n, last, upper, best))
            if gap is None or best-upper < gap:
                gap, where = best-upper, n
    result = (checked, changes, simple, gap, where)
    if result != (4_166_579, 558, 4_166_517, 236 if exact else 167, 315):
        raise AssertionError(result)
    print("Column sums with the exact correction" if exact else "Three-polygon check by column sums", *result)


if __name__ == "__main__":
    verify(5_000_000)
