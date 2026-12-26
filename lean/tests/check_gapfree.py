"""Check the paired boundary and gap-filling construction (Python 3.9+).

Each query is one prescribed bit of N!a(N). Graph tests generate that bit
from the isolated Burnside layer. Random tests use arbitrary allowed
coefficient tables. --schedule-only never evaluates a coefficient.
"""
from collections import defaultdict
from math import comb
from random import Random
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from check_decoder import coefficients, count


def valuation(n):
    assert n > 0
    return (n & -n).bit_length()-1


def windows(d):
    for k in range(1, d+1):
        r = d % k
        lo = k + comb(max(0, 2*k-d), 2)
        hi = 1+(d+k)*d.bit_length()+(k*(d+1)-r*(k-r))//2
        yield d+k, lo, hi


@dataclass(frozen=True)
class Run:
    u: int
    v: int
    a: int
    w: int

    def supports(self):
        return range(self.a, self.a+self.w)


def rectangles(d):
    cols = list(windows(d))
    edges = sorted({h for _, lo, hi in cols for h in (lo, hi)})
    for u, v in zip(edges, edges[1:]):
        live = [s for s, lo, hi in cols if lo <= u < hi]
        if live:
            run = Run(u, v, live[0], len(live))
            assert list(run.supports()) == live
            yield run


def fill(gap, step, d, pool):
    """Choose at most 200 whole rounds, without consuming any on failure."""
    def greedy(g):
        take = defaultdict(int)
        for w in range(min(d, g), 0, -1):
            if g >= w and pool.get(w):
                n = min(g//w, len(pool[w]))
                take[w] = n
                g -= n*w
                if not g:
                    break
        if not g and sum(take.values()) <= 200:
            return [w for w, n in take.items() for _ in range(n)]
    if not gap:
        return []
    for g in (gap, gap+step):
        trial = greedy(g)
        if trial:
            return trial
    # The certified large-d fallback in FillGap.lean uses 100 pairs.
    # A pair may repeat a width, even in all 100 groups.
    if d >= 10000 and d >= 500000*(step.bit_length()-2):
        q, r = divmod(gap+step, 100)
        def pair(x):
            return next([i, x-i] for i in range(1, x)
                        if len(pool.get(i, ())) >= 200 and len(pool.get(x-i, ())) >= 200)
        return pair(q)*(100-r) + pair(q+1)*r
    # A less conservative fallback for small layers.
    D = d//10
    if D < 4:
        return None
    g = gap + step
    groups = (g+D-1)//D
    if groups > 100:
        return None
    take = defaultdict(int)
    for j in range(groups):
        x = g//groups + (j < g % groups)
        for i in range(1, (x+1)//2):
            k = x-i
            if len(pool.get(i, ())) > take[i] and len(pool.get(k, ())) > take[k]:
                take[i] += 1
                take[k] += 1
                break
        else:
            return None
    return [w for w, n in take.items() for _ in range(n)]


def schedule(d, start):
    p = (2*d).bit_length()-1
    step = 2 << p
    pool, boundary = defaultdict(list), []
    for r in rectangles(d):
        for j in range(min(p, r.v-r.u)):
            boundary.append((r, j))
        for z in range(r.u+p, r.v):
            pool[r.w].append((r, z))
    # At a final descent, each small width persists for an entire height gap.
    if d >= 64:
        assert all(len(pool[w]) >= d//2-p for w in range(1, d//10+1))
    addr, cur, lost = {}, start, 0
    def place(key, w):
        nonlocal cur
        assert key not in addr
        addr[key] = cur
        cur += w
    for r, j in boundary:
        gap = (r.a-cur) % step
        take = fill(gap, step, d, pool)
        if take is None:
            lost += gap
            cur += gap
        else:
            assert len(take) <= 200 and sum(take) % step == gap
            for w in take:
                place(pool[w].pop(), w)
        assert cur % step == r.a
        place((r, -j-1), r.w)
    for w in sorted(pool):
        while pool[w]:
            place(pool[w].pop(), w)
    size = sum(hi-lo for _, lo, hi in windows(d))
    assert cur-start == size+lost
    assert 64*(d+1)**2 <= start and cur <= 64*(d+2)**2 + 3*(d+1)**4 <= 2**(5*(d+1))
    return addr, cur, size, lost


def queries(d, addr):
    """Return (order, normalized height) for each unscaled ticket."""
    p = (2*d).bit_length()-1
    out = {}
    for r in rectangles(d):
        for s in r.supports():
            shift = valuation(comb(s, r.a))
            for h in range(r.u, r.v):
                z = h+p-shift
                if r.v-r.u < p:
                    key = -(h-r.u)-1
                elif z < r.u+p:
                    key = -(z-r.u)-1
                elif z < r.v:
                    key = z
                else:
                    key = -(r.v-1-h)-1
                n = addr[r, key]+s-r.a
                b = h
                if r.v-r.u >= p and z < r.v:
                    b = z+valuation(comb(n, r.a))-p
                assert 0 <= b and comb(d+1, 2)+b < n
                out[s, h] = n, b
    assert len(out) == len({n for n, b in out.values()}) == sum(hi-lo for _, lo, hi in windows(d))
    return out


def evaluate(n, row):
    return sum(a*comb(n, s) for s, a in row.items() if a)


@lru_cache(maxsize=512)
def inverse_rows(w, offset):
    """Gauss-Jordan inversion over F2 using binary row masks."""
    a = []
    for j in range(w):
        n = offset+j
        mask = sum(1 << k for k in range(w) if k & n == k)
        a.append(mask | (1 << (w+j)))
    for i in range(w):
        p = next(j for j in range(i, w) if (a[j] >> i) & 1)
        a[p], a[i] = a[i], a[p]
        for j in range(w):
            if i != j and (a[j] >> i) & 1:
                a[j] ^= a[i]
    return tuple(v >> w for v in a)


def decode(d, table, replies):
    p = (2*d).bit_length()-1
    row = {s: 0 for s, _, _ in windows(d)}
    seen = set()

    def read(s, h):
        assert (s, h) not in seen
        seen.add((s, h))
        n, b = table[s, h]
        return replies[n] ^ ((evaluate(n, row) >> b) & 1)

    for r in rectangles(d):
        adj = {s: valuation(comb(s, r.a)) for s in r.supports()}
        if r.v-r.u >= p:
            for z in range(r.u, r.u+p):
                for s in r.supports():
                    h = z+adj[s]-p
                    if h >= r.u:
                        row[s] += read(s, h) << h
            for z in range(r.u+p, r.v):
                mask = sum(read(s, z+adj[s]-p) << (s-r.a) for s in r.supports())
                origin = table[r.a, z-p][0]
                inv = inverse_rows(r.w, (origin-r.a) % (1 << r.w.bit_length()))
                for s in r.supports():
                    digit = bin(inv[s-r.a] & mask).count("1") % 2
                    row[s] += digit << (z+adj[s]-p)
        for h in range(max(r.u, r.v-p), r.v):
            for s in r.supports():
                if r.v-r.u < p or h >= r.v-p+adj[s]:
                    row[s] += read(s, h) << h
    assert seen == set(table)
    return row


def check(n, random_trials, scheduling, verbose):
    cur, used, last_gap = 0, 0, 0
    rng = Random(177)
    totals = [1 << comb(i, 2) for i in range(n+1)]
    for d in range(1, n+1):
        start = max(cur, 64*(d+1)**2)
        addr, end, size, lost = schedule(d, start)
        if lost or start != cur:
            last_gap = d
        used += size
        cur = end
        if verbose or d in (1, 6, 12, 20, 50, 100, n):
            print(f"d={d} probes={used} last={cur-1} holes={lost} excess={cur-used}", flush=True)
        if scheduling:
            continue
        table = queries(d, addr)
        skip = comb(d+1, 2)
        exact = coefficients(d)
        for trial in range(random_trials+1):
            if trial:
                x = {s: rng.getrandbits(hi-lo) << lo for s, lo, hi in windows(d)}
            else:
                x = {s: exact[s] >> skip for s, _, _ in windows(d)}
            assert all(x[s] % (1 << lo) == 0 and x[s] < 1 << hi for s, lo, hi in windows(d))
            replies = {N: (evaluate(N, x) >> b) & 1 for N, b in table.values()}
            y = decode(d, table, replies)
            assert y == x, (d, trial)
            if not trial:
                for k in range(d, n+1):
                    term = evaluate(k, y) << (skip+comb(k, 2))
                    assert term % (1 << (k*d)) == 0
                    totals[k] += term >> (k*d)
    if not scheduling:
        from math import factorial
        assert all(v == count(k)*factorial(k) for k, v in enumerate(totals))
        print(f"Burnside 0..{n} and {random_trials} random tables per layer passed")
    print(f"Last layer with a gap through {n}: {last_gap}")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("n", nargs="?", type=int, default=12)
    parser.add_argument("--random", type=int, default=2)
    parser.add_argument("--schedule-only", action="store_true")
    parser.add_argument("--verbose", action="store_true")
    args = parser.parse_args()
    if args.n < 0 or args.random < 0 or not __debug__:
        parser.error("Use nonnegative arguments with assertions enabled")
    check(args.n, args.random, args.schedule_only, args.verbose)
