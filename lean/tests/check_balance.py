"""Test each step of the potential bound on small consecutive Pascal blocks.
Run with python3 -B tests/check_balance.py. No third-party imports.
"""
from argparse import ArgumentParser
from fractions import Fraction as F
from itertools import combinations, product
from math import comb
from random import Random

from check_sparse import valuation


def depths(matrix,t):
    """Smith exponents capped at t via minimum-valuation elimination."""
    mask = (1<<t)-1
    A = [[v & mask for v in row] for row in matrix]
    n = len(A)
    beta = []
    for p in range(n):
        v,i,j = min((valuation(A[i][j],t),i,j) for i in range(p,n) for j in range(p,n))
        if v == t:
            return beta+[t]*(n-p)
        beta.append(v)
        A[i],A[p] = A[p],A[i]
        for row in A:
            row[j],row[p] = row[p],row[j]
        inv = pow(A[p][p] >> v,-1,1<<t)
        for i in range(p+1,n):
            m = (A[i][p] >> v)*inv
            for j in range(p,n):
                A[i][j] = (A[i][j]-m*A[p][j]) & mask
    return beta


def brute(matrix,t):
    """Enumerate the group independently and count its reductions."""
    n = len(matrix)
    H = {tuple(sum(a*b for a,b in zip(c,col)) % (1<<t) for col in zip(*matrix))
         for c in product(range(1<<t), repeat=n)}
    result = []
    prev = 1
    for i in range(t):
        size = len({tuple(x % (1<<(i+1)) for x in v) for v in H})
        rank = (size//prev).bit_length()-1
        result.extend([i]*(rank-len(result)))
        prev = size
    return result+[t]*(n-len(result))


def test(S,t,start,rng):
    w,D = len(S),max(S)
    runs = w-sum(b == a+1 for a,b in zip(S,S[1:]))
    mask = (1<<t)-1
    g = [[int(i == j) for j in S] for i in S]
    N = start
    beta = [0]*w
    active = 0
    for block in range(t):
        A = [[comb(N+i,s) for s in S] for i in range(w)]
        B = (2*runs+1)*(D+1).bit_length()+(N+w).bit_length()
        actual = depths(A,B+1)[-1]
        assert actual <= B
        before = beta
        vals = []
        for row in A:
            f = [valuation(sum(a*x for a,x in zip(row,v)) & mask,t) for v in g]
            a = min(f)
            vals.append(a)
            if a < t:
                active += 1
                p = f.index(a)
                pivot = g[p][:]
                for i,v in enumerate(f):
                    if a == v:
                        sign = 1 if i == p else -1
                        g[i] = [(x+sign*y)&mask for x,y in zip(g[i],pivot)]
                after = depths(g,t)
                if w*t <= 8:
                    assert after == brute(g,t)
                changed = [i for i in range(w) if after[i] != beta[i]]
                assert len(changed) == 1
                i = changed[0]
                assert beta[i] <= a and beta[i]+1 == after[i]
                beta = after
            N += 1
        assert all(a <= b+actual for a,b in zip(sorted(vals),beta))
        r = rng.choice((F(1,2),F(3,4),F(9,10),F(15,16)))
        old,new = (sum(r**v for v in vec) for vec in (before,beta))
        assert old-new >= (1-r)*(r**actual*new-w*r**t)
        assert sum(beta) == active
    return t


def run(trials):
    rng = Random(9186)
    cases = blocks = 0
    for w in range(1,5):
        for S in combinations(range(7),w):
            for t in range(1,6):
                blocks += test(S,t,rng.randrange(7,60),rng)
                cases += 1
    for _ in range(trials):
        D = rng.randrange(1,31)
        S = sorted(rng.sample(range(D+1),rng.randrange(1,min(10,D+2))))
        blocks += test(S,rng.randrange(1,24),rng.randrange(D,2000),rng)
        cases += 1
    print(f"Verified {cases} rectangles and {blocks} consecutive blocks.")


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--trials",type=int,default=500)
    args = p.parse_args()
    if not __debug__ or args.trials < 0:
        p.error("Enable assertions and use a nonnegative trial count")
    run(args.trials)
