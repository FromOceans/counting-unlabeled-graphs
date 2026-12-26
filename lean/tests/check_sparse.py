"""One bit at each new order, for arbitrary sparse binomial columns.
The schedule depends only on the windows. Run from the tests directory.
"""
from math import comb, factorial, isqrt
from argparse import ArgumentParser
from random import Random
from check_extremal import offset_data, low_cut, tight, family
from check_decoder import coefficients, count


def valuation(x, width):
    return (x & -x).bit_length()-1 if x else width


def strips(d, z, h, grain):
    if grain in ("split","all"):
        ends = sorted({x for a,b in zip(z,h) if grain == "all" or a < b for x in (a,b)})
        for u,v in zip(ends,ends[1:]):
            active = [i for i in range(d) if z[i] <= u and v <= h[i]]
            if active:
                yield u,v,active,h
        return
    # Round only the upper endpoints. Columns introduced halfway
    # through a strip start with a nontrivial power of two.
    if grain is None:
        grain = max(1,isqrt(d**3*d.bit_length()))
    assert grain >= 1
    end = [-(-y//grain)*grain if z[i] < y else 0 for i,y in enumerate(h)]
    u = 0
    for v in sorted(set(end)-{0}):
        active = [i for i in range(d) if end[i] >= v and z[i] < v]
        u = max(u,min(z[i] for i in active))
        yield u,v,active,end
        u = v


def plan(d,z,h,first,grain):
    """Yield a pivot update or a skipped order. No coefficients or answers enter."""
    N = first
    D = 2*d
    for u,v,S,end in strips(d,z,h,grain):
        width = v-u
        mod = 1 << width
        mask = mod-1
        left = sum(v-max(u,z[i]) for i in S)
        # Maintain generators for the difference module over Z / 2^width.
        basis = [[1 << (max(u,z[i])-u) if i == j else 0 for j in S] for i in S]
        skipped = 0
        while left:
            row = [comb(N,d+i+1) & mask for i in S]
            values = [sum(a*b for a,b in zip(row,g)) & mask for g in basis]
            f = min(valuation(x,width) for x in values)
            if f == width:
                skipped += 1
                yield N,None
            else:
                pivots = [j for j,x in enumerate(values) if x >> f & 1]
                p = pivots[0]
                pivot = basis[p]
                yield N,(u,v,S,u+f,pivot)
                for j in pivots[1:]:
                    basis[j] = [(a-b)&mask for a,b in zip(basis[j],pivot)]
                basis[p] = [(2*a)&mask for a in pivot]
                left -= 1
            N += 1
        assert all(not any(g) for g in basis)
        assert skipped <= D+1+(D+1)*D*N.bit_length()
        yield None,(u,v,S,end)


def query(d,N,h,truth):
    return sum(comb(N,d+i+1)*x for i,x in enumerate(truth)) >> h & 1


def trial(d,truth,z,h,base,lows,first,grain):
    """The only access to truth before final verification is through query()."""
    x = [lows[i] % (1 << z[i]) for i in range(d)]
    for i in range(d):
        if z[i] >= h[i]:
            x[i] = base[i] + ((x[i]-base[i]) % (1 << h[i]))
    used = slots = 0
    for N,step in plan(d,z,h,first,grain):
        if N is None:
            u,v,S,end = step
            for i in S:
                if v == end[i]:
                    x[i] = base[i]+((x[i]-base[i]) % (1 << h[i]))
            continue
        assert N == first+slots
        slots += 1
        if step is None:
            continue
        u,v,S,level,pivot = step
        assert 64*(d+1)**2 <= N and N+1 <= 1 << (5*(d+1))
        assert level + comb(d+1,2) < N
        reply = query(d,N,level,truth)
        used += 1
        if reply != query(d,N,level,x):
            for i,p in zip(S,pivot):
                x[i] = (x[i]+(p << u)) % (1 << v)
    assert x == truth, (d,x,truth)
    return used,slots,x


def graph_data(d):
    b = d.bit_length()**2
    cuts,offsets,lows = offset_data(d,b)
    original = coefficients(d)
    truth,z,h,base,low = [],[],[],[],[]
    for k in range(1,d+1):
        truth.append(original[d+k] >> comb(d+1,2))
        bottom = low_cut(d,k,b)
        z.append(max(tight(d,k)[0],bottom))
        h.append(family(d+k,k).bit_length()+cuts[k])
        base.append(offsets[k])
        low.append(lows[k] if bottom >= z[-1] else 0)
    return truth,z,h,base,low


def finish(rows,n):
    total = 1 << comb(n,2)
    for d,x in enumerate(rows,1):
        val = sum(comb(n,d+i+1)*c for i,c in enumerate(x))
        total += (val << (comb(n,2)+comb(d+1,2))) >> (n*d)
    q,r = divmod(total,factorial(n))
    assert not r and q == count(n)


def random_data(d,rng):
    z = [rng.randrange(2*d+1) for _ in range(d)]
    h = [rng.randrange(4*d+1) for _ in range(d)]
    base = [rng.getrandbits(5*d+1) for _ in range(d)]
    truth = [b + rng.getrandbits(j) for b,j in zip(base,h)]
    low = [x % (1 << j) for x,j in zip(truth,z)]
    return truth,z,h,base,low


def exhaustive():
    # Test arbitrary low residues and all choices of the remaining bits.
    from itertools import product
    tested = 0
    for d in (1,2,3):
        first = 64*(d+1)**2
        for windows in product(((0,0),(0,2),(1,2),(2,4),(3,1)),repeat=d):
            z,h = map(list,zip(*windows))
            base = [11+3*i for i in range(d)]
            for grain in (1,3,'split'):
                seen = set()
                sample = [(N,step[3]) for N,step in plan(d,z,h,first,grain)
                          if N is not None and step is not None]
                for tail in product(*(range(1 << max(0,b-a)) for a,b in windows)):
                    truth = [base[i] + ((1 << min(z[i],h[i]))-1) + (tail[i] << z[i]) for i in range(d)]
                    low = [x % (1 << j) for x,j in zip(truth,z)]
                    used,_,_ = trial(d,truth,z,h,base,low,first,grain)
                    transcript = tuple(query(d,N,t,truth) for N,t in sample)
                    assert len(transcript) == used and transcript not in seen
                    seen.add(transcript)
                    tested += 1
    print(f"Checked {tested} small transcripts including disjoint, empty and overlapping windows.")


def choose_plan(d,z,h,first):
    # Compare schedules before looking at the first reply.
    def length(grain):
        return sum(N is not None for N,_ in plan(d,z,h,first,grain))
    return min((1,"split"),key=length)


def hybrid(n,trials):
    rng = Random(333152)
    rows = []
    cursor = need = probes = positions = last = 0
    for d in range(1,n+1):
        start = max(64*(d+1)**2,cursor)
        data = graph_data(d)
        mode = choose_plan(d,*data[1:3],start)
        used,slots,x = trial(d,*data,start,mode)
        need += sum(max(0,b-a) for a,b in zip(data[1],data[2]))
        probes += used
        assert need == probes
        positions += slots
        cursor = start+slots
        if slots:
            last = cursor-1
        rows.append(x)
        finish(rows,d)
        for _ in range(trials):
            trial(d,*random_data(d,rng),start,"split")
        if d in (12,20,24,n):
            print(f"hybrid n={d} minimum={need} used={probes} slots={positions} last={last}")


def check(n,trials):
    rng = Random(1629)
    for grain in [1,None]:
        rows = []
        total = probes = need = 0
        last = 0
        for d in range(1,n+1):
            start = 64*(d+1)**2 + total
            data = graph_data(d)
            used,slots,x = trial(d,*data,start,grain)
            probes += used
            total += slots
            need += sum(max(0,b-a) for a,b in zip(data[1],data[2]))
            if slots:
                last = start+slots-1
            rows.append(x)
            finish(rows,d)
            for _ in range(trials):
                trial(d,*random_data(d,rng),start,grain)
            if d in (12,20,24,n):
                print(f"grain={grain} n={d} minimum={need} used={probes} slots={total} last={last}")
        if grain == 1:
            assert probes == need


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("n",type=int,nargs="?",default=20)
    parser.add_argument("--random",type=int,default=2)
    parser.add_argument("--exhaustive",action="store_true")
    parser.add_argument("--hybrid",action="store_true",help="compare exact schedules and reuse safety gaps")
    args = parser.parse_args()
    if not __debug__ or args.n < 1 or args.random < 0:
        parser.error("Use positive n, nonnegative trials and enabled assertions")
    if args.exhaustive:
        exhaustive()
    if args.hybrid:
        hybrid(args.n,args.random)
    else:
        check(args.n,args.random)
