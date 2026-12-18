"""Second finite-range calculation in standard Python, with a distinct enumeration.

For a quick check pass --limit 20000. The default rechecks the full range.
This independent implementation is slower than the proof's C program.
"""
from array import array
from functools import cache
from math import gcd
from argparse import ArgumentParser


def full_raw(limit):
    # P_box(r)=2*sum_{i<=r} phi(i).
    phi = array('q', range(limit+1))
    for p in range(2, limit+1):
        if phi[p] == p:
            for k in range(p, limit+1, p):
                phi[k] -= phi[k]//p
    for k in range(1, limit+1):
        phi[k] += phi[k-1]
    raw = array('q', [0])*(limit+1)
    # Use complementary divisor j=2n/g, as opposed to g in range.c.
    for j in range(2, 2*limit+1):
        step = j if j % 2 else j//2
        weight = (4 if j % 2 else 2)*phi[j//2]
        add = weight
        for n in range(step, limit+1, step):
            raw[n] += add
            add += weight
    return raw


def unrestricted(k):
    # For 1<=x<=k/3 sum floor((k-x)/2)+1, then k-2x+1 to k/2.
    # sum_{j=0}^m floor(j/2) = floor(m^2/4).
    h, a = k//2, k//3
    return ((k-1)**2//4 - (k-a-1)**2//4 + a
            + (h-a)*(k+1) - h*(h+1) + a*(a+1))


@cache
def primitive(k):
    total = unrestricted(k)
    u = 2
    while u <= k:
        q = k//u
        v = k//q
        total -= (v-u+1)*primitive(q)
        u = v+1
    return total


def factor(x):
    p = 2
    while p*p <= x:
        if x % p == 0:
            e = 0
            while x % p == 0:
                e += 1
                x //= p
            yield p, e
        p = 3 if p == 2 else p+2
    if x > 1:
        yield x, 1


def correction(n):
    if n % 5:
        return 0
    ds = [1]
    for p, e in factor(2*n//5):
        ds = [k*p**j for k in ds for j in range(e+1)]
    return sum(g*primitive(n//g) for g in ds)


def lower(m, raw):
    s = 1
    for p, e in factor(2*m):
        if p % 4 == 1:
            return 0
        s *= (p**(e+1)-1)//(p-1)
    return raw[m]-s+1


def main():
    p = ArgumentParser()
    p.add_argument('--limit', type=int, default=5_000_000)
    nmax = p.parse_args().limit
    if not 666 <= nmax <= 5_000_000:
        raise ValueError('Limit must lie between 666 and 5000000.')
    # Check the recursive polygon computation by an explicit enumeration.
    for k in range(1, 61):
        check = sum(gcd(x,y) == 1 and 2*x+y <= k and x+2*y <= k
                    for x in range(1,k+1) for y in range(k+1))
        if check != primitive(k):
            raise AssertionError(k)
    raw = full_raw(nmax)
    best = direct = corrected = visited = 0
    misses = []
    for n in range(6,nmax+1):
        if n % 6 == 0:
            if raw[n] > best:
                best = max(best, lower(n,raw))
        elif n >= 106:
            visited += 1
            if raw[n] < best:
                direct += 1
            elif raw[n]-correction(n) < best:
                corrected += 1
            else:
                misses.append(n)
    print(f'limit={nmax} tested={visited} raw_sufficient={direct} '
          f'corrected={corrected} exceptions={misses}')
    if misses != [117,189,315,567] or visited != nmax-105-(nmax//6-17):
        raise AssertionError('Unexpected exceptions or wrong count.')


if __name__ == '__main__':
    main()
