"""Exhaust the smooth-partition witnesses and check projected cut coordinates."""
from argparse import ArgumentParser
from functools import lru_cache
from math import gcd, prod
from check_bulk import prime_word
from check_decoder import partitions, weight

word = lru_cache(None)(prime_word)


def largest(i):
    return word(i)[0] if i > 1 else 1


def smooth(i,p):
    return prod(q for q in word(i) if q < p)


def projected(cycles,p,j):
    assert largest(j) <= p
    total = 0
    for x in cycles:
        a = largest(x)
        assert a >= p
        t = x//a
        u = smooth(t,p)
        if largest(j) < p:
            total += gcd(u,j)
            continue
        v = j//p
        total += gcd(u,v)
        if a == p:
            total += (p-1)*gcd(t,v)
        if t%p == 0:
            w = prod(q for q in word(t//p) if q <= p)
            assert p*p*w <= x
            total += gcd(p*w, v if a == p else j)-gcd(u,v)
    return total


def partitions_dp(n,p):
    table = [1]+[0]*n
    for i in range(1,n+1):
        if largest(i) < p:
            for j in range(i,n+1):
                table[j] += table[j-i]
    return table


def full_rank(rows,cols):
    # Nonsingularity mod a prime certifies it over the rationals.
    mod = 1000000007
    a = [[weight(row+col)%mod for col in cols] for row in rows]
    for i in range(len(a)):
        b = next(j for j in range(i,len(a)) if a[j][i])
        a[b],a[i] = a[i],a[b]
        inv = pow(a[i][i],-1,mod)
        for j in range(i+1,len(a)):
            v = a[j][i]*inv%mod
            for k in range(i,len(a)):
                a[j][k] = (a[j][k]-v*a[i][k])%mod


def check(n):
    blocks = rows = pairs = 0
    for p in range(5,n+1):
        if largest(p) != p:
            continue
        t = partitions_dp(n//p,p)
        keys = set()
        for b in range(n//(p+1)+1):
            parts = [s for s in partitions(b) if all(largest(x)<p for x in s)]
            assert len(parts) == t[b]
            r = [tuple(p*x for x in s) for s in parts]
            c = [s+(1,)*(n-(p+1)*b) for s in parts]
            full_rank(r,c)
            for row in r:
                rem = n-sum(row)
                keys.add((rem,tuple(sum(gcd(x,j) for x in row)
                                    for j in range(1,rem+1) if largest(j)<p)))
            blocks += 1
        assert len(keys) == sum(t[:n//(p+1)+1])
        rows += len(keys)
    # Check each cycle independently. Contributions add across histories.
    for p in range(2,n+1):
        if largest(p) == p:
            for i in range(5,n+1):
                if largest(i) < p:
                    continue
                for j in range(5,n+1):
                    if largest(j)<=p and word(j)<word(i):
                        assert projected([i],p,j) == gcd(i,j)
                        pairs += 1
    return blocks,rows,pairs


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("n",type=int,nargs="?",default=60)
    args = parser.parse_args()
    if args.n < 5:
        parser.error("Choose n at least five")
    totals = [0,0,0]
    for n in range(5,args.n+1):
        for k,x in enumerate(check(n)):
            totals[k] += x
    print("Through order",args.n,"verified blocks, distinct rows, coordinate tests:",*totals)
