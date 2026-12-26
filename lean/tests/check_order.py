"""Compare the one-pass Lean algorithm against the cycle-index formula."""
from argparse import ArgumentParser
from math import gcd
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from check_decoder import ROOT, count
from check_bulk import prime_word


def traversal(n):
    """Count keys and calls layer by layer, without a recursive cache."""
    menu = sorted(range(5,n+5),key=prime_word,reverse=True)+[4,3,2,1]
    states = {(n,(0,)*len(menu))}
    keys, calls = 0, 1
    for k,i in enumerate(menu):
        keys += len(states)
        future = menu[k+1:]
        cross = [gcd(i,j) for j in future]
        children = set()
        for s,v in states:
            for r in range(s//i+1):
                calls += 1
                t = s-i*r
                children.add((t,tuple(x+r*d if j <= t else 0
                                      for j,x,d in zip(future,v[1:],cross))))
        states = children
    return [keys,calls]


def check(n):
    expected = [count(i) for i in range(n+1)]
    sizes = [traversal(i) for i in range(n+1)]
    code = f"""import GraphCounts.OrderWork
open GraphCounts.BitLayer.OnePass

def main : IO Unit := do
  let expected : Array Nat := #{expected}
  let sizes : Array (Array Nat) := #{str(sizes).replace('[', '#[')[1:]}
  for i in [0:{n+1}] do
    let target := expected[i]!
    let p := evaluate i 0
    if p.1 != i.factorial * target || count i != target then
      throw (IO.userError s!"Incorrect exact count at {{i}}")
    for m in [1,2,6,97,998244353,1000000007] do
      let got := countMod i m
      if got != target % m then
        throw (IO.userError s!"At {{i}} mod {{m}} expected {{target % m}}, got {{got}}")
    let calls := p.2.keys.foldl (fun t q => t + Cut.arity q) 1
    if sizes[i]! != #[p.2.size,calls] then
      throw (IO.userError s!"Traversal mismatch at {{i}}")
    if i <= 8 && Cut.calls i 0 != calls then
      throw (IO.userError s!"Charge mismatch at {{i}}")
    IO.println s!"Matched order {{i}}, {{p.2.size}} cache entries, {{calls}} calls."
    (← IO.getStdout).flush
"""
    with TemporaryDirectory() as folder:
        source = Path(folder)/"TestOrders.lean"
        source.write_text(code,encoding="utf-8")
        run(["lake","env","lean","--run",str(source)],cwd=ROOT,check=True)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("n",type=int,nargs="?",default=20)
    args = p.parse_args()
    if args.n < 0:
        p.error("Use a nonnegative order")
    check(args.n)
