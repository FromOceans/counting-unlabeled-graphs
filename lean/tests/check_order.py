"""Compare the one-pass Lean algorithm against the cycle-index formula."""
from argparse import ArgumentParser
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from check_decoder import ROOT, count


def check(n):
    expected = [count(i) for i in range(n+1)]
    code = f"""import GraphCounts.OrderCount
open GraphCounts.BitLayer.OnePass

def main : IO Unit := do
  let expected : Array Nat := #{expected}
  for i in [0:{n+1}] do
    let target := expected[i]!
    let p := evaluate i 0
    if p.1 != i.factorial * target || count i != target then
      throw (IO.userError s!"Incorrect exact count at {{i}}")
    for m in [1,2,6,97,998244353,1000000007] do
      let got := countMod i m
      if got != target % m then
        throw (IO.userError s!"At {{i}} mod {{m}} expected {{target % m}}, got {{got}}")
    IO.println s!"Matched order {{i}}, {{p.2.size}} cache entries."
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
