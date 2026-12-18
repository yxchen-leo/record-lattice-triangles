"""Rational checks for the displayed constants and corner estimates.

Only the finite constant checks are associated with the proof. The corner
samples illustrate the separate asymptotic theorem.
"""
from fractions import Fraction as Q
from math import isqrt, prod
from lattice_count import factor, norm_reps


def check(truth):
    if not truth:
        raise ArithmeticError('constant or sample check failed')


def local_table():
    caps = {2:'2', 3:'1.45', 5:'2.23', 7:'1.05', 13:'1.21', 17:'1.07'}
    # Round 1/sqrt(p) upwards. Cube the result to eliminate p^(e/3).
    for p, cap in caps.items():
        v = Q(10**7, isqrt(10**14*p))
        for e in range(6):
            b = Q(e+1)
            if p % 4 == 1:
                b += sum((e+1-i)*(3 if i == 1 else 4)*v**i for i in range(1,e+1))
            check(b**3 <= Q(cap)**3*p**e)
        if p % 4 == 1:
            check(Q(28,p**2) <= Q(cap))
            check(1+3*v+4*v*v/(1-v) < 4)
    check(prod(map(Q,caps.values())) < 9)
    check((2+3*Q(1,5))**3 < 29)
    check(Q(7,6)**3 < 2)
    # Tile estimate with A<=11/7 and sqrt(2)<99/70.
    check(Q(99,70)**2 > 2)
    check(Q(99,70)*(Q(3,2)*Q(11,7)-Q(1,4)) < 3)
    for j,gain in [(2,Q(7,6)), (3,Q(4,3)), (6,Q(14,9))]:
        check((1-Q(j-1,37))**2*Q(37,38)*gain > Q(53,50))
    check(216**3 > 10_000_000)
    check(Q(27,10)**16 > 5_000_000 and Q(27,10)**17 > 10_000_000)
    check(Q(18*216*55+36,5_000_000) < Q(43,1000) < Q(27,500))
    check(Q(9*216*55+36,5_000_000) < Q(1,40))
    print('Rational estimates: six local factors, tiling, replacement, final error OK')


def corner_samples():
    tested = 0
    for p in range(5,501,4):
        if factor(p) != ((p,1),):
            continue
        x,y = norm_reps(p)[0]
        # rho=conjugate(lambda)/lambda. Scale the j-th power by p^j.
        u,v = x*x-y*y,-2*x*y
        a,b,den = 1,0,1
        dirs = []
        plus = minus = Q(1)
        for j in range(1,13):
            a,b,den = a*u-b*v, a*v+b*u, den*p
            c,s = a,b
            while c < abs(s):
                c,s = -s,c
            c,s = Q(c,den), Q(s,den)
            check(c*c+s*s == 1 and s != 0)
            dirs.append((c,s))
            if s>0:
                plus = min(plus,s)
            else:
                minus = min(minus,-s)
            check(max(plus,minus)*2*j >= 1)
            check(2*den*min(plus,minus)**2 >= 1)
            dx,dy = minus/8,plus/8
            for co,si in dirs:
                if si>0:
                    check(co*(1-dy)+si*(1-dx) > 1)
                else:
                    check(co*(1-dx)-si*(1-dy) > 1)
            check((dx*dy*1024*j/4)**2 * den >= 1)
            tested += 1
    print(f'Additional exact corner samples: {tested}')


if __name__ == '__main__':
    local_table()
    corner_samples()
