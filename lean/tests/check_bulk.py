"""Check joint tail prediction, with optional direct tests of the Lean decoder."""
from argparse import ArgumentParser
from collections import Counter
from math import comb, factorial, gcd
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
from check_decoder import ROOT, partitions, weight, count
from check_extremal import cutoff, low_cut, tight, family


def prime_word(i):
    p, factors = 2, []
    while p*p <= i:
        while i % p == 0:
            factors.append(p)
            i //= p
        p += 1
    if i > 1:
        factors.append(i)
    return tuple(reversed(factors))


def bulk_table(n, budget):
    """All deficits at once. Weight already includes the permutation factor."""
    cap = max(map(budget,range(1,n+1)),default=0)
    lengths = sorted(range(5,min(n+1,cap+4)+1),key=prime_word,reverse=True)+[4,3,2]
    states = {(0,0,0,(0,)*len(lengths)):1}
    peak = 1
    for index,i in enumerate(lengths):
        cross = [gcd(i,j)-1 for j in lengths[index+1:]]
        new = Counter()
        for (d,k,w,F),value in states.items():
            room = (n-d)//(i-1)
            if i > 4:
                room = min(room,(cap-w)//(i-4))
            for b in range(room+1):
                a = d+(i-1)*b
                v = w+max(i-4,0)*b
                G = tuple(x+b*y for x,y in zip(F[1:],cross))
                mult = factorial(d+k+i*b)//(factorial(d+k)*i**b*factorial(b))
                e = b*(i//2+F[0])+comb(b,2)*(i-1)
                new[a,k+b,v,G] += (value*mult) << e
        states = new
        peak = max(peak,len(states))
    out = Counter()
    for (d,k,w,_),v in states.items():
        if d and w <= budget(d):
            out[d,k] += v
    return out,peak


def oracle(n,budget):
    table,peak = bulk_table(n,budget)
    data = bytearray(b"1")*(64*(n+2)**2+3*(n+1)**4)
    rows,used,old,closed,nonzero = [[0]],0,0,0,0
    for d in range(1,n+1):
        b = budget(d)
        true,known = Counter(),Counter()
        for P in partitions(d):
            k = len(P)
            term = weight(tuple(x+1 for x in P)) >> comb(k,2)
            true[k] += term
            if sum(max(x-3,0) for x in P) <= b:
                known[k] += term
        step = 1 << (2*d).bit_length()
        page = (64*(d+1)**2+3*d**4)//step+1
        for k in range(1,d+1):
            K = table[d,k]
            assert K == known[k], (d,k,K,known[k])
            z0 = tight(d,k)[0]
            z1 = low_cut(d,k,b)
            z = max(z0,z1)
            h = family(d+k,k).bit_length()+cutoff(d,k,b)
            old += max(0,h-z)
            if d-k <= b+2:
                assert true[k] == K
                h = 0
                closed += 1
            assert 0 <= true[k]-K < 1 << h
            assert (true[k]-(K if z == z1 else 0)) % (1 << z) == 0
            nonzero += (h > z)
            for j in range(z,h):
                N = d+k+(page+j)*step
                sample = sum(comb(N,d+t)*x for t,x in true.items())
                data[N] = 48+((sample >> j)&1)
                used += 1
        rows.append([0]+[table[d,k] for k in range(1,d+1)])
    print(f"n={n}, {peak} states at peak, {closed} full columns, "
          f"{nonzero} queried columns, {used} reads (previously {old}).",flush=True)
    return rows,data


def check_lean(rows,data,expression):
    n = len(rows)-1
    arr = "#["+",\n".join("#"+str(row) for row in rows)+"]"
    expected = [count(i) for i in range(n+1)]
    code = f"""import GraphCounts.BulkExecutable
open GraphCounts.BitLayer GraphCounts.BitLayer.Excess

def B : Nat → Nat := {expression}
def rows : Array (Array Nat) := {arr}
def main (args : List String) : IO Unit := do
  let buf ← IO.FS.readBinFile args.head!
  let reply := fun i : Nat => if buf[i]? == some 48 then 0 else 1
  let tab := fun d k : Nat => (rows[d]!)[k]!
  let expected : Array Nat := #{expected}
  for d in [0:{n+1}] do
    for k in [1:d+1] do
      if BulkDP.table B d k != tab d k then
        throw (IO.userError s!"Incorrect DP result at {{d}},{{k}}")
      if known B d k != tab d k then
        throw (IO.userError s!"Wrong subtotal at {{d}},{{k}}")
    if bulkRead B tab d reply != expected[d]! then
      throw (IO.userError s!"Graph count mismatch at {{d}}")
    IO.println s!"Verified all columns and the graph count at {{d}}."
    (← IO.getStdout).flush
  if bulkRun B {n} reply != expected[{n}]! then
    throw (IO.userError "Internal subtotal mismatch")
  if BulkDP.run B {n} reply != expected[{n}]! then
    throw (IO.userError "Cached decoder mismatch")
  IO.println "Lean checked all subtotals, all counts and both self-contained decoders."
"""
    with TemporaryDirectory() as td:
        path = Path(td)/"Trial.lean"
        path.write_text(code,encoding="utf-8")
        bits = Path(td)/"bits"
        bits.write_bytes(data)
        run(["lake","env","lean","--run",str(path),str(bits)],cwd=ROOT,check=True)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("n",type=int,nargs="?",default=12)
    p.add_argument("--budget",type=int)
    p.add_argument("--lean",action="store_true")
    args = p.parse_args()
    if not __debug__ or args.n < 0 or (args.budget is not None and args.budget < 0):
        p.error("Use nonnegative inputs and enable assertions")
    if args.budget is None:
        budget,expr = lambda d:d.bit_length()**2,"budget"
    else:
        budget,expr = lambda d:args.budget,f"fun _ => {args.budget}"
    trial = oracle(args.n,budget)
    if args.lean:
        check_lean(*trial,expr)
