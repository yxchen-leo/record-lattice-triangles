"""Exact counts for A372915 via oriented lattices. Standard Python >=3.10."""
from functools import cache
from math import isqrt,gcd
from itertools import accumulate
import argparse
from pathlib import Path

@cache
def factor(n):
    assert n>=1
    ans=[]
    p=2
    while p*p<=n:
        if n%p==0:
            a=0
            while n%p==0:
                n//=p
                a+=1
            ans.append((p,a))
        p+=1+(p>2)
    if n!=1:ans.append((n,1))
    return tuple(ans)

@cache
def divs(n):
    a=[1]
    for p,e in factor(n):
        a=[k*p**j for j in range(e+1) for k in a]
    return tuple(a)

@cache
def split(n):
    m=1
    for p,e in factor(n):
        if p%4==1:m*=p**e
    return m

@cache
def norm_reps(a):
    # Modulo multiplication by i. Only the positive real half of the real axis.
    return tuple((x,y) for x in range(1,isqrt(a)+1)
                 if (y:=isqrt(a-x*x))**2+x*x==a)

def gauge(x,y,reps):
    return min(max(abs(x*u-y*v),abs(y*u+x*v)) for u,v in reps)


def times(z,w):
    x,y=z
    u,v=w
    x,y=x*u-y*v,x*v+y*u
    while x<=0 or y<0:x,y=y,-x
    return x,y

@cache
def squarefree_reps(k):
    if any(e>2 for _,e in factor(k)):return ()
    return tuple((x,y) for x,y in norm_reps(k)
                 if all(e==1 or (x%p==0 and y%p==0) for p,e in factor(k)))

@cache
def filters(s):
    for_count={}
    for k in divs(s):
        sign=(-1)**sum(e for _,e in factor(k))
        for w in squarefree_reps(k):
            reps=tuple(sorted(times(z,w) for z in norm_reps(s//k)))
            dual=tuple(sorted((y,x) if y else (x,0) for x,y in reps))
            key=min(reps,dual)
            for_count[key]=for_count.get(key,0)+sign
    return tuple((r,c) for r,c in for_count.items() if c)

def primitive_table(a,N,reps):
    # Number of primitive directions, modulo i, fitting one of the squares.
    data=[0]*(N+1)
    if a==1:
        phi=list(range(N+1))
        for p in range(2,N+1):
            if phi[p]==p:
                for j in range(p,N+1,p):phi[j]-=phi[j]//p
        return list(accumulate([2*v for v in phi]))
    assert reps
    # Do not identify conjugates when the list of permitted rotations is asymmetric.
    for x in range(1,isqrt(2*N*N//a)+1):
        for y in range(isqrt(2*N*N//a-x*x)+1):
            if gcd(x,y)!=1:continue
            h=gauge(x,y,reps)
            if h<=N:data[h]+=1
    return list(accumulate(data))

def isosceles(n):
    ans=0
    for i in divs(n*n):
        j=n*n//i
        t=gcd(i,j)
        a=isqrt(i//t)
        b=isqrt(j//t)
        assert i==a*a*t and j==b*b*t
        reps=norm_reps(t)
        if not reps:continue
        if 4*i>=i+j:ok=gauge(2*a,0,reps)<=n
        else:ok=gauge(a,b,reps)<=n
        ans+=int(ok)
    return ans

class Exact:
    def __init__(self,N):
        self.N=N
        self.P={}
    def number(self,n):
        assert 1<=n<=self.N
        D=2*n
        S=split(D)
        h=sum(divs(D//S))*S
        marked=0
        for s in divs(S):

            for reps,c in filters(s):
                if reps not in self.P:self.P[reps]=primitive_table(s,self.N,reps)
                marked+=c*sum(g*self.P[reps][n//g] for g in divs(D//s))
        oriented=marked-h+1
        sym=isosceles(n)
        assert oriented>=sym and (oriented+sym)%2==0,(n,marked,h,oriented,sym)
        return (n,marked,h,sym,oriented,(oriented+sym)//2)
def main():
    p=argparse.ArgumentParser()
    p.add_argument('N',type=int)
    p.add_argument('--bfile',type=Path,help='optional A372915 b-file by Felix Huber')
    args=p.parse_args()
    expected={}
    if args.bfile:
        for line in args.bfile.read_text(encoding='utf8').splitlines():
            fields=line.split()
            if fields and fields[0].isdigit():expected[int(fields[0])]=int(fields[1])
    E=Exact(args.N)
    print('n,marked,h,isosceles,oriented,classes')
    for n in range(1,args.N+1):
        result=E.number(n)
        if n in expected:assert expected[n]==result[-1],(result,expected[n])
        print(*result,sep=',')
if __name__=='__main__':main()
