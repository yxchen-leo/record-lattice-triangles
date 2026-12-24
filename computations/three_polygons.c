/* Independent integer verification of the three-polygon bounds
   for A372916.R1.H2. See docs/lean-bridge.md.
   Compile e.g. cc -O3 -std=c11 three_polygons.c -o three_polygons .
   Add -DEXACT_ISOSCELES for the refined bound on both sides.
   Add -DSIEVE_RECORDS without -DEXACT_ISOSCELES to emit candidates for
   scripts/sieve_intervals.py. No floating point and no input files. */
#ifdef SMALL_CRT
extern int printf(const char *, ...);
extern void *calloc(unsigned long long, unsigned long long);
extern void free(void *);
extern void exit(int);
#else
#include <stdio.h>
#include <stdlib.h>
#endif
typedef long long I;
#ifndef LIMIT
#define LIMIT 5000000
#endif
#if LIMIT > 10000000 || LIMIT < 666
#error "Use a limit between 666 and 10000000 inclusive."
#endif
static const int N=LIMIT;
static I *allocI(int n) {
    I *p=(I*)calloc(n+1,sizeof(I));
    if (!p) exit(2);
    return p;
}
/* Number of vectors x>0, y>=0 on the shell max(u*x+v*y, u*y+v*x)=k.
   We use (u,v)=(1,0),(2,1),(3,2). */
static int shell(int k, int u, int v) {
    if (u==1) return 2*k;
    int y0=(k%u)*v%u; /* v*v=1 (mod u) */
    int ymax=k/(u+v);
    int card=y0>ymax ? 0 : 1+(ymax-y0)/u;
    return 2*card-(k%u==0)-(k%(u+v)==0);
}
static I *primitive(int u,int v) {
    I *P=allocI(N);
    for(int i=1;i<=N;i++) P[i]=shell(i,u,v);
    for(int i=1;i<=N;i++) {
        if(P[i]<0)exit(3);
        for(int j=i+i;j<=N;j+=i) P[j]-=P[i];
    }
    for(int i=1;i<=N;i++)P[i]+=P[i-1];
    return P;
}
/* For n=p*t this array stores sum_{g|2t} g*P[floor(p*t/g)]. */
static I *counts(int u,int v) {
    I *P=primitive(u,v);
    int p=u*u+v*v;
    I *M=allocI(N/p);
    for(int g=1;g<=2*(N/p);g++){
        int step=(g%2==0 ? g/2:g);
        for(int t=step;t<=N/p;t+=step) M[t]+=g*P[(p*t)/g];
    }
    free(P);
    return M;
}
int main(void){
    I *M=counts(1,0), *C5=counts(2,1), *C13=counts(3,2);
    I *H=allocI(N);
    int *split=(int*)calloc(N+1,sizeof(int));
    I *factor=allocI(N);
    unsigned char *composite=(unsigned char*)calloc(N+1,1);
    if(!split || !composite)exit(2);
    for(int i=1;i<=N;i++){split[i]=1;factor[i]=1;}
    for(int p=2;p<=N;p++)if(!composite[p]){
        for(int j=2*p;j<=N;j+=p)composite[j]=1;
        int e=1;
        for(I q=p;q<=N;q*=p,++e)
            for(int j=(int)q;j<=N;j+=(int)q) {
                if(p%4==1)split[j]*=p;
                /* The original sieve counts all divisors. The refined version
                   allows only even exponents at primes p = 3 (mod 4). */
#ifdef EXACT_ISOSCELES
                int mult=(p%4==3 ? 1 : 2);
#else
                int mult=2;
#endif
                int old=mult*(e-1)+1;
                if (factor[j]%old) exit(8);
                factor[j]=factor[j]/old*(mult*e+1);
            }
    }
    /* H[n]=sum_{k|2n,split(k)=1} 2n/k */
    for(int k=1;k<=2*N;k++){
        int step=(k%2==0?k/2:k);
        if(step>N || split[step]>1) continue;
        for(int n=step;n<=N;n+=step)H[n]+=(2*n)/k;
    }
    I best=0, gap=9000000000000000000LL;
    int last=0, where=0, count=0, fail=0, unnecessary=0, hits=0;
    for(int n=6;n<=N;n++){
        I sub=(n%5==0 ? C5[n/5] : (n%13==0 ? C13[n/13] : 0));
        if (sub>M[n] || factor[n]>=2*n || H[n]<2*n) exit(9);
        I bound=M[n]-sub;
        if(n%6==0){
            if(split[n]!=1 && split[n]!=5 && split[n]!=13)continue;
#ifdef EXACT_ISOSCELES
            I lower=bound-H[n]+factor[n];
#else
            I lower=bound-H[n]+1;
#endif
            if(lower>best){
                best=lower;last=n;hits++;
#ifdef SIEVE_RECORDS
                printf("candidate %d\n", n);
#endif
            }
        } else if(n>=106) {
            count++;
            if(M[n]<best) unnecessary++;
#ifdef EXACT_ISOSCELES
            I upper=bound-H[n]+factor[n];
#else
            I upper=bound-H[n]+1+factor[n];
#endif
            if(upper>=best) {
                if(fail<25)printf("unresolved n=%d m=%d upper=%lld lower=%lld split=%d\n",n,last,upper,best,split[n]);
                fail++;
            }
            if(best-upper<gap){gap=best-upper;where=n;}
            if(last<6 || last>=n || last%6) exit(5);
        }
    }
#ifdef EXACT_ISOSCELES
    printf("Exact isosceles correction ");
#endif
    printf("limit=%d checked=%d witnesses=%d simple=%d minimum_gap=%lld at=%d unresolved=%d\n",
            N,count,hits,unnecessary,gap,where,fail);
    free(M); free(C5); free(C13); free(H); free(factor); free(split); free(composite);
    return fail!=0 || count!=N-105-(N/6-17);
}
