/* Finite comparison in "Record indices for congruence classes of lattice
   triangles". Compile with cc -O3 -std=c11 range.c -o range.
   All calculations use integers. No external data is required.

   SMALL_CRT supports a minimal Windows toolchain without system headers.
   With a standard compiler the normal C headers below are used. */
#ifdef SMALL_CRT
extern int printf(const char *, ...);
extern void *calloc(unsigned long long, unsigned long long);
extern void free(void *);
extern void exit(int);
#else
#include <stdio.h>
#include <stdlib.h>
#include <limits.h>
_Static_assert(INT_MAX >= 2147483647, "32-bit int required");
_Static_assert(LLONG_MAX >= 9223372036854775807LL, "64-bit long long required");
#endif

typedef long long I;
enum { N = 5000000 };

static I *array(int n) {
    I *p = (I*)calloc(n+1, sizeof(I));
    if (!p) exit(2);
    return p;
}

/* Lattice points x>0, y>=0 on shell k. Use the square for p=1 and
   the intersection max(2x+y,x+2y)<=k for p=5. */
static int shell(int k, int p) {
    if (p == 1) return 2*k;
    int b = k/3, r = k%2;
    int c = (b < r ? 0 : 1+(b-r)/2);
    return 2*c - (k%2 == 0) - (k%3 == 0);
}

static I *counts(int p) {
    I *P = array(N);
    for (int k=1; k<=N; ++k) P[k] = shell(k,p);
    for (int k=1; k<=N; ++k) {
        if (P[k]<0) exit(3);
        for (int j=k+k; j<=N; j+=k) P[j] -= P[k];
    }
    for (int k=1; k<=N; ++k) P[k] += P[k-1];
    I *M = array(N/p);
    /* At n=p*t the divisor condition on g is g | 2*t. */
    for (int g=1; g<=2*(N/p); ++g) {
        int step = g%2 ? g : g/2;
        for (int t=step; t<=N/p; t+=step) M[t] += g*P[(p*t)/g];
    }
    free(P);
    return M;
}

int main(void) {
    I *raw = counts(1), *pairs = counts(5), *sigma = array(N);
    unsigned char *split = (unsigned char*)calloc(N+1,1);
    unsigned char *composite = (unsigned char*)calloc(N+1,1);
    if (!split || !composite) return 2;
    for (int p=2; p<=N; ++p) if (!composite[p]) {
        for (int j=p+p; j<=N; j+=p) composite[j] = 1;
        if (p%4 == 1) {
            for (int j=p; j<=N; j+=p) split[j] = 1;
        }
    }
    for (int g=1; g<=2*N; ++g) {
        int step = g%2 ? g : g/2;
        for (int n=step; n<=N; n+=step) sigma[n] += g;
    }
    I best = 0, gap = 9000000000000000000LL;
    int last = 0, where = 0, tested = 0, easy = 0, missed = 0;
    const int exceptions[4] = {117,189,315,567};
    for (int n=6; n<=N; ++n) {
        if (n%6 == 0) {
            if (!split[n]) {
                I lower = raw[n]-sigma[n]+1;
                if (lower > best) {
                    best = lower;
                    last = n;
                }
            }
        } else if (n>=106) {
            if (last<6 || last>=n || last%6 || split[last]) return 4;
            ++tested;
            I upper = raw[n] - (n%5 ? 0 : pairs[n/5]);
            if (raw[n] < best) ++easy;
            if (upper >= best) {
                printf("direct check required n=%d\n", n);
                if (missed>=4 || n!=exceptions[missed]) return 5;
                ++missed;
            } else if (best-upper < gap) {
                gap = best-upper;
                where = n;
            }
        }
    }
    printf("limit=%d tested=%d raw_sufficient=%d direct=%d min_gap=%lld at=%d\n",
           N,tested,easy,missed,gap,where);
    free(raw);
    free(pairs);
    free(sigma);
    free(composite);
    free(split);
    return !(tested==4166579 && missed==4 && gap>0);
}
