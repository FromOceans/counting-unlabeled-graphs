"""Compare every Lean sparse query and reconstructed answer with independent data."""
from argparse import ArgumentParser
from itertools import zip_longest
from math import comb
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from check_decoder import count, ROOT
from check_sparse import graph_data, plan, query


def fixture(n):
    cursor = 64
    samples = {}
    for d in range(1,n+1):
        first = max(64*(d+1)**2,cursor)
        truth,z,h,_,_ = graph_data(d)
        cursor = first
        for N,step in plan(d,z,h,first,"all"):
            if N is None:
                continue
            assert N == cursor
            cursor += 1
            if step is None:
                continue
            j = step[3]
            digit = comb(N,2)-N*d+comb(d+1,2)+j
            assert N not in samples
            samples[N] = digit,query(d,N,j,truth)
    return samples


def check(n):
    samples = fixture(n)
    expected = [count(i) for i in range(n+1)]
    columns = [graph_data(d)[0] for d in range(1,n+1)]
    rows = "#["+",".join("#"+str(row) for row in columns)+"]"
    answers = bytearray(b"?"*(1+max(samples,default=0)))
    for N,(_,value) in samples.items():
        answers[N] = 48+value
    source = f"""import GraphCounts.SparseExecutable
open GraphCounts.BitLayer GraphCounts.BitLayer.Sparse

def main (args : List String) : IO Unit := do
  let buf ← IO.FS.readBinFile args.head!
  let reply := fun (i : Nat) => if buf[i]? == some 48 then 0 else 1
  let expected : Array Nat := #{expected}
  let coeff : Array (Array Nat) := {rows}
  for d in [0:{n+1}] do
    let p := Fast.book Excess.budget d
    if d > 0 then do
      let row := p.data d reply
      for k in [1:d+1] do
        let got := row.get (d+k)
        let want := (coeff[d-1]!)[k-1]!
        if got != want then do
          throw (IO.userError s!"Column {{d}},{{k}} expected {{want}}, got {{got}}")
    let result := Fast.run p d reply
    if result != expected[d]! then
      throw (IO.userError s!"Mismatch at {{d}}, expected {{expected[d]!}}, got {{result}}")
    if d == {n} then
      for (i,j) in Fast.schedule p do
        IO.println s!"ASK {{i}} {{j}}"
    IO.println s!"Matched order {{d}}"
"""
    with TemporaryDirectory() as td:
        path = Path(td)/"RunSparse.lean"
        path.write_text(source,encoding="utf-8")
        data = Path(td)/"bits"
        data.write_bytes(answers)
        out = run(["lake","env","lean","--run",str(path),str(data)],
                  cwd=ROOT,stdout=-1,stderr=-2,text=True)
        if out.returncode:
            raise RuntimeError(out.stdout)
        out = out.stdout
    actual = [tuple(map(int,s.split()[1:])) for s in out.splitlines() if s.startswith("ASK ")]
    wanted = [(N,j) for N,(j,_) in samples.items()]
    for i,(a,b) in enumerate(zip_longest(actual,wanted),1):
        assert a == b, f"Query {i} got {a}, expected {b} ({len(actual)} vs {len(wanted)} queries)"
    assert [int(s.split()[-1]) for s in out.splitlines() if s.startswith("Matched order ")] == list(range(n+1))
    print(f"Matched Lean schedule ({len(actual)} bits, last order {max(samples,default=0)}) "
          f"and {n*(n+1)//2} coefficients and Burnside counts through n={n}.")


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("n",type=int,nargs="?",default=6)
    args = p.parse_args()
    if not __debug__ or args.n < 0:
        p.error("Use a nonnegative n and enable assertions")
    check(args.n)
