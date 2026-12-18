"""Exact divisor test in the proof of the record comparison.

A passing node covers all its multiples in the same gcd class, by the
monotonicity proved in the paper. No floating point arithmetic is used.
"""
from functools import cache
from math import gcd, isqrt


@cache
def divisors(d):
    small = [i for i in range(1, isqrt(d)+1) if d % i == 0]
    return small + [d//i for i in reversed(small) if i*i != d]


@cache
def sigma(d):
    return sum(divisors(d))


def witness(q, j):
    for u in ((2, 4, 8, 16) if j == 2 else (j,)):
        for s in divisors(q):
            b = q//s
            if s <= u or u*b % 6:
                continue
            k = s - s % u
            if not (0 < k < s and k % u == 0 and gcd(q, u) == 1):
                raise AssertionError((q, u, s))
            # (k/s)^2 * sigma_{-1}(2*b*u)/sigma_{-1}(2*q) >= 53/50
            if 50*k*k*sigma(2*b*u) >= 53*s*u*sigma(2*q):
                return u, s
    return None


def visit_class(j):
    primes = [p for p in range(2, 37)
              if len(divisors(p)) == 2 and gcd(p, j) == 1]
    seen = 0
    passing = 0
    largest_internal = 0

    def dfs(q, start):
        nonlocal seen, passing, largest_internal
        seen += 1
        if gcd(q, 6) * j != 6:
            raise AssertionError(q)
        if witness(q, j) is not None:
            passing += 1
            return
        if q >= 5_000_000:
            raise AssertionError(f'uncovered index {q}')
        largest_internal = max(largest_internal, q)
        for i in range(start, len(primes)):
            dfs(q*primes[i], i)

    dfs(6//j, 0)
    print(f'j={j} visited={seen} passing={passing} largest_internal={largest_internal}')
    return seen


if __name__ == '__main__':
    totals = [visit_class(j) for j in (2, 3, 6)]
    if totals != [420, 333, 52]:
        raise AssertionError(totals)
