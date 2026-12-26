"""Rational certificates for the extremal coefficient windows. Python 3.9+."""
from fractions import Fraction as F
from math import lcm, comb, gcd, isqrt, prod, factorial
from collections import Counter
from functools import lru_cache
from argparse import ArgumentParser


@lru_cache(None)
def factor(n):
    return next((p for p in range(2, isqrt(n)+1) if not n % p), n)


def left(q, t):
    # Unit mass, mean deficit q+t. Deficits q and 2q+1.
    return q + t*t/(q+1)


def right(q, t):
    # Deficit q+1 with the largest proper divisor of q+2 as a length.
    b = q+1
    a = max(1, (q+2)//factor(q+2)-1)
    r = (1-t)/(b-a)
    g = gcd(a+1, b+1)-1
    return a*r*r + 2*g*r*(1-r) + b*(1-r)**2


def upper(d, k):
    q, r = divmod(d, k)
    t = F(r, k)
    return k*k*max(left(q, t), right(q, t))


def pair_value(a, b, d, k):
    if a == b:
        assert a*k == d
        return k*d
    y = F(d-k*a, b-a)
    return a*(k-y)**2 + b*y*y + 2*(gcd(a+1, b+1)-1)*y*(k-y)


def all_pairs(d, k):
    # Independent two-support enumeration, including deficits larger than d.
    q = d//k
    return max(pair_value(a, b, d, k) for a in range(1, q+1)
               for b in range(q+1, 2*q+2))


@lru_cache(None)
def prime_data(d):
    S, W, m = F(0), 0, 0
    rows = []
    for a in range(1, d+1):
        if factor(a+1) == a+1:
            if m:
                rows.append((m, S, W, (a*S-m)/(a*m-W)))
            m, S, W = m+1, S+F(1, a), W+a
    rows.append((m, S, W, F(0)))
    return rows


def dual(d, k):
    if d == k:
        return F(2*k), F(k)
    for m, S, W, cut in prime_data(d):
        if k >= cut*d:
            if m*k <= S*d:
                return k/S, F(0)
            den = W*S-m*m
            return (W*k-m*d)/den, (m*k-S*d)/den
    raise AssertionError


def lower(d, k):
    lam, mu = dual(d, k)
    return lam*k-mu*d


def check_dual(d, k):
    # Clear denominators and independently check the inequalities in PrimeDual.
    lam, mu = dual(d, k)
    P = [p for p in range(2,d+2) if factor(p) == p]
    w = {p:max(F(0), lam/(p-1)-mu) for p in P}
    D = lcm(lam.denominator, mu.denominator, *(v.denominator for v in w.values()))
    L, M = int(lam*D), int(mu*D)
    v = {p:int(w[p]*D) for p in P}
    assert L >= 0 and M >= 0 and all(L <= (p-1)*(v[p]+M) for p in P)
    assert sum(v.values()) == k*D
    assert sum((p-1)*v[p] for p in P) <= d*D
    cost = sum((p-1)*v[p]**2 for p in P)
    assert cost == (k*L-d*M)*D
    z = -(-(lower(d,k)+max(2*k-d,0))//2)
    assert 2*D*D*z+cost+2*D*M*d < 2*D*L*k+D*D*(max(2*k-d,0)+2)
    return z


def window(d, k):
    even = max(2*k-d, 0)
    L, U = lower(d, k), upper(d, k)
    z = max(k+comb(even, 2), -(-(L+even)//2))
    h = 1 + (d+k)*d.bit_length() + (U+k)//2
    return z, h


@lru_cache(None)
def family(s, k):
    """Fixed-point-free permutations of s elements with k cycles."""
    if k == 0:
        return int(s == 0)
    if s < 2*k:
        return 0
    return (s-1)*(family(s-1,k)+family(s-2,k-1))


@lru_cache(None)
def parity_top(d, k):
    """Maximum floor of the relaxed exponent with its parity correction."""
    s = d+k
    best = -1
    for x in range(2,s//k+1):
        B = s-k*x
        if not B:
            best = max(best,(k*k*x-k*(x%2))//2)
            continue
        for y in range(s//k+1,d+2):
            C, A = y-x, k*y-s
            r = A*A*x+2*A*B*gcd(x,y)+B*B*y-C*(A*(x%2)+B*(y%2))
            best = max(best,r//(2*C*C))
    return best-comb(k,2)


@lru_cache(None)
def tight(d,k):
    # Intersect with the original triangular window via the decoder's active test.
    check_dual(d,k)
    top = parity_top(d,k)
    assert top <= (upper(d,k)+k)//2
    h = family(d+k,k).bit_length()+top
    lo,hi = window(d,k)
    assert lo < h <= hi
    return lo,h


def count_bits(n):
    old = new = delta_l = 0
    for d in range(1, n+1):
        for k in range(1, d+1):
            z, h = window(d, k)
            r = d%k
            lo = k+comb(max(2*k-d, 0), 2)
            hi = 1 + (d+k)*d.bit_length() + (k*(d+1)-r*(k-r))//2
            assert lo <= z < h <= hi, (d,k,z,h,lo,hi)
            old += hi-lo
            new += h-z
            delta_l += z-lo
    return old, new, delta_l


def partitions(d, lo=1):
    if d == 0:
        yield ()
    for j in range(lo, d+1):
        for tail in partitions(d-j, j):
            yield (j,)+tail


def exponent(parts):
    lengths = [a+1 for a in parts]
    return sum(i//2 for i in lengths)+sum(gcd(i,j)-1 for t,i in enumerate(lengths) for j in lengths[:t])


def verify(n):
    seen = 0
    for d in range(1, n+1):
        bounds = {k:tight(d,k) for k in range(1,d+1)}
        mins, maxs, coeff, sizes = {}, {}, Counter(), Counter()
        for parts in partitions(d):
            k = len(parts)
            e = exponent(parts)
            z, h = bounds[k]
            r = d-k
            P = max(r,6*r-4*k-2)
            W = sum(max(a-3,0) for a in parts)
            assert 4*e + P*W <= 2*k*(k+1) + P*r
            if 5*r <= k:
                assert e >= comb(k-r+1,2)+r*r+(k-3*r)*W
            assert z <= e < h, (d,k,parts,e,z,h)
            mins[k] = min(mins.get(k,e), e)
            maxs[k] = max(maxs.get(k,e), e)
            mult = prod((a+1)**m*factorial(m) for a,m in Counter(parts).items())
            sizes[k] += factorial(d+k)//mult
            coeff[k] += (factorial(d+k)//mult) << e
            seen += 1
        for k in range(1,d+1):
            assert sizes[k] == family(d+k,k)
            assert maxs[k] <= parity_top(d,k)
            if d-k <= k:
                P = max(d-k,6*(d-k)-4*k-2)
                assert parity_top(d,k) == (2*k*(k+1)+P*(d-k))//4
            assert upper(d,k) == all_pairs(d,k), (d,k)
            z,h = bounds[k]
            assert coeff[k] % (1 << z) == 0 and coeff[k].bit_length() <= h
            assert 2*mins[k] <= lower(d,k)+10*d
            assert upper(d,k) <= 2*maxs[k]+10*d
    print(f"Checked {seen} partitions through deficit {n}.")


def quadratic_integral(f, a, b):
    return (f(a)+4*f((a+b)/2)+f(b))*(b-a)/6


def certificate(Q=1024, prime_limit=10000):
    # Accumulate outward-rounded enclosures to avoid unrelated denominators.
    scale = 10**22
    ul = uu = ll = lu = 0
    for q in range(1,Q):
        a, b = F(1,q+1), F(1,q)
        def A(x):
            return x*x*left(q,1/x-q)
        def B(x):
            return x*x*right(q,1/x-q)
        l,r = a,b
        assert A(a) < B(a) and B(b) <= A(b)
        for _ in range(48):
            m = (l+r)/2
            if A(m) < B(m):
                l = m
            else:
                r = m
        s = quadratic_integral(B,a,l)+quadratic_integral(A,r,b)
        ul += int(s*scale)
        uu += int((s+(r-l)*b)*scale)+1
    x = F(1,Q)
    ul += int((x*x/2-x**3/3)*scale)
    uu += int(x*x/2*scale)+1
    end = F(1)
    for m, S, W, cut in prime_data(prime_limit):
        if not cut:
            break
        assert cut <= end
        if m >= 2:
            def L(t):
                return (W*t*t-2*m*t+S)/(W*S-m*m)
            s = quadratic_integral(L,cut,end)
            ll += int(s*scale)
            lu += int(s*scale)+1
        end = cut
    lu += int(end**3/3*scale)+1
    lo,hi = F(ul-lu,8*scale),F(uu-ll,8*scale)
    print(f"U integral in [{ul}/{scale}, {uu}/{scale}]")
    print(f"L integral in [{ll}/{scale}, {lu}/{scale}]")
    print(f"Quartic coefficient in [{lo}, {hi}] (approx. {float(lo):.12f}, {float(hi):.12f})")
    return lo,hi


def cutoff(d,k,b):
    top = parity_top(d,k)
    r = d-k
    P = max(r,6*r-4*k-2)
    return min(top,max(0,2*k*(k+1)+P*(r-b-1))//4)


def low_cut(d,k,b):
    r = d-k
    if 5*r > k:
        return 0
    return comb(k-r+1,2)+r*r+(k-3*r)*(b+1)


def offset_data(d,b):
    # Full unrestricted enumeration, independent of the pruned Lean search.
    offsets, lows = Counter(), Counter()
    cuts = {k:cutoff(d,k,b) for k in range(1,d+1)}
    for parts in partitions(d):
        k = len(parts)
        e = exponent(parts)
        if e > cuts[k] or e < low_cut(d,k,b):
            waste = sum(max(a-3,0) for a in parts)
            assert waste <= b
            centralizer = prod((a+1)**m*factorial(m) for a,m in Counter(parts).items())
            term = (factorial(d+k)//centralizer) << e
            if e > cuts[k]:
                offsets[k] += term
            if e < low_cut(d,k,b):
                lows[k] += term
    return cuts, offsets, lows


def offset_savings(n,both=False):
    result = 0
    for d in range(1,n+1):
        for r in range(d):
            k = d-r
            lo, hi = tight(d,k)
            new = family(d+k,k).bit_length()+cutoff(d,k,d.bit_length()**2)
            first = max(lo,low_cut(d,k,d.bit_length()**2)) if both else lo
            result += (hi-lo)-max(0,new-first)
    return result


def decode_trial(n, use_offsets=False, both=False):
    from check_decoder import ROOT, coefficients, count, Path, TemporaryDirectory, run
    use_offsets = use_offsets or both
    data = bytearray(b"1")*(64*(n+2)**2+3*(n+1)**4)
    used = 0
    carries = 0
    rows = [[]]
    for d in range(1,n+1):
        full = coefficients(d)
        row = [(0,0,0,0)]
        if use_offsets:
            cuts, offsets, lows = offset_data(d,d.bit_length()**2)
        step = 1 << (2*d).bit_length()
        page = (64*(d+1)**2+3*d**4)//step+1
        for k in range(1,d+1):
            lo,hi = tight(d,k)
            base = 0
            if use_offsets:
                hi = family(d+k,k).bit_length()+cuts[k]
                base = offsets[k]
                true = full[d+k] >> comb(d+1,2)
                assert 0 <= true-base < 1 << hi
                carries += int((true >> hi) > (base >> hi))
            cut = check_dual(d,k)
            low = 0
            if both:
                bottom = low_cut(d,k,d.bit_length()**2)
                if cut < bottom:
                    low = lows[k]
                    cut = bottom
                assert (true-low) % (1 << cut) == 0
                lo = max(lo,cut)
            row.append((cut,hi,base,low))
            for h in range(lo,hi):
                N = d+k+(page+h)*step
                assert 64*(d+1)**2+3*d**4 <= N < 64*(d+2)**2+3*(d+1)**4
                val = sum(comb(N,i)*c for i,c in enumerate(full) if c)
                data[N] = 48 + ((val >> (comb(d+1,2)+h)) & 1)
                used += 1
        rows.append(row)
    print(f"Generated {used} samples through {n}, {carries} carries at the cutoff.",flush=True)
    expected = [count(i) for i in range(n+1)]
    limits = "#["+",\n".join("#["+",".join(f"({z},{h},{c},{v})" for z,h,c,v in row)+"]" for row in rows)+"]"
    if both:
        values = "(startAt budget d k, heightAt budget d k, offset budget d k, lowValue budget d k)"
        call = "GraphCounts.BitLayer.Excess.both budget"
    elif use_offsets:
        values = "(minExponent d k, heightAt budget d k, offset budget d k, 0)"
        call = "GraphCounts.BitLayer.Excess.run budget"
    else:
        values = "(minExponent d k, cap d k, 0, 0)"
        call = "GraphCounts.BitLayer.Extremal.run"
    source = f"""import GraphCounts.TwoSided
open GraphCounts.BitLayer.Excess
open GraphCounts.BitLayer.Extremal

def bounds : Array (Array (Nat × Nat × Nat × Nat)) := {limits}

def main (args : List String) : IO Unit := do
  let samples ← IO.FS.readBinFile args.head!
  for d in [1:{n+1}] do
    for k in [1:d+1] do
      let got := {values}
      let want := (bounds[d]!)[k]!
      if got != want then
        throw (IO.userError s!"At {{d}},{{k}} expected {{want}}, got {{got}}")
  IO.println "All Lean endpoints agree with the independent rational calculation."
  (← IO.getStdout).flush
  let o := fun i : Nat => if samples[i]? == some 49 then 1 else 0
  let actual ← (List.range {n+1}).mapM fun m => do
    let got := {call} m o
    IO.println s!"Order {{m}} gives {{got}}"
    (← IO.getStdout).flush
    pure got
  let expected : List Nat := {expected}
  if actual != expected then
    throw (IO.userError s!"Expected {{expected}}, got {{actual}}")
  IO.println s!"Matched {{actual}} using {used} sample bits."
"""
    with TemporaryDirectory() as directory:
        path = Path(directory) / "Trial.lean"
        path.write_text(source, encoding="utf-8")
        replies = Path(directory) / "bits.txt"
        replies.write_bytes(data)
        run(["lake","env","lean","--run",str(path),str(replies)],check=True,cwd=ROOT)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--verify", type=int, default=30)
    parser.add_argument("--bands", type=int, default=1024)
    parser.add_argument("--limit", type=int, default=10000)
    parser.add_argument("--decode", type=int, help="also exercise the Lean decoder through this order")
    parser.add_argument("--offset", action="store_true", help="check pruned high terms and their carries")
    parser.add_argument("--both", action="store_true", help="also compute the low residues")
    args = parser.parse_args()
    if not __debug__ or args.bands < 1 or args.limit < 2:
        parser.error("Enable assertions, use at least one band and prime limit >= 2")
    if args.decode is not None:
        decode_trial(args.decode, args.offset, args.both)
    verify(args.verify)
    certificate(args.bands,args.limit)
    for n in (12, 20, 50, 100, 200):
        cost = sum(tight(d,k)[1]-tight(d,k)[0] for d in range(1,n+1) for k in range(1,d+1))
        print(n, count_bits(n), cost, cost-offset_savings(n), cost-offset_savings(n,True))
