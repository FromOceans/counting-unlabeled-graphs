"""Check prime projections and count their distinct keys by exact arithmetic."""
from argparse import ArgumentParser
from functools import lru_cache
from itertools import product
from math import isqrt, prod
from check_decoder import partitions


def primes(limit):
    flag = bytearray([1])*(limit+1)
    for j in range(2,isqrt(limit)+1):
        if flag[j]:
            for i in range(j*j,limit+1,j):
                flag[i] = 0
    return [i for i in range(2,limit+1) if flag[i]]


def tables(n):
    # Euler's pentagonal number recurrence and partial sums of the numerator.
    idx = []
    k = 1
    while k*(3*k-1)//2 <= n:
        idx.extend((k*(3*k-1)//2,k*(3*k+1)//2))
        k += 1
    p = [1]+[0]*n
    prefix = [1]*(n+1)
    sign = 1
    j = 0
    for i in range(1,n+1):
        if j < len(idx) and idx[j]==i:
            sign += -1 if j%4<2 else 1
            j += 1
        prefix[i] = sign
        value = 0
        for a in range(0,j-3,4):
            value += p[i-idx[a]]+p[i-idx[a+1]]-p[i-idx[a+2]]-p[i-idx[a+3]]
        for a in range(j-j%4,j):
            value += p[i-idx[a]] if a%4<2 else -p[i-idx[a]]
        p[i] = value
    return p,prefix


def key_count(n,q,p,prefix):
    # Delete all multiples of q except q itself from the partition series.
    return sum(prefix[k]*p[n-k*q] for k in range(n//q+1))


def direct_test(p,prefix):
    words = 0
    for n in range(2,13):
        ps = primes(n)
        legal = list(partitions(n))
        assert p[n]==len(legal)
        keys = {q:{tuple(sorted(x for x in L if x%q)) for L in legal} for q in ps}
        for q in ps:
            assert len(keys[q])==key_count(n,q,p,prefix)
        for m in product(*(range(n//i+1) for i in range(1,n+1))):
            L = tuple(i for i,b in enumerate(m,1) for _ in range(b))
            w = sum(L)
            hits = []
            for q in ps:
                K = tuple(x for x in L if x%q)
                hit = K in keys[q]
                assert hit == (sum(K)<=n and (w-n)%q==0)
                if hit:
                    hits.append(q)
            if w==n:
                assert hits==ps
            else:
                assert abs(w-n)%prod(hits)==0 and prod(hits)<=n*n
                assert not hits or prod(hits)<=max(1,len(hits)-1)*n
            words += 1
    return words


def sample(n,p,prefix,ps,den):
    # Try the first (den-1)*k eligible primes. Scale the average by 1-1/den.
    # The product of the smallest k+1 must exceed k*n.
    @lru_cache(None)
    def cost(q):
        return key_count(n,q,p,prefix)
    candidates = []
    for k in range(1,(n*n).bit_length()+1):
        lo = 0
        while lo+k<len(ps) and prod(ps[lo:lo+k+1])<=k*n:
            lo += 1
        keep = ps[lo:lo+(den-1)*k]
        if len(keep)==(den-1)*k:
            candidates.append((sum(map(cost,keep)),k,keep[0],keep[-1]))
    s,k,lo,hi = min(candidates)
    print(f"{n:7} 1/{den:<2} {k:3} {lo:5} {hi:5} {s/p[n]:.8g}")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("orders",nargs="*",type=int,default=[1000,10000,50000,100000])
    args = parser.parse_args()
    if min(args.orders)<2:
        parser.error("Choose orders at least two")
    p,prefix = tables(max(12,max(args.orders)))
    print("All local-box inputs through order 12:",direct_test(p,prefix))
    ps = primes(5000)
    print("      n err    k   min   max  terms/p(n)")
    for n in args.orders:
        for den in (3,4,10):
            sample(n,p,prefix,ps,den)
