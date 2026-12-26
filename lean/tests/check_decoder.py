"""Run the Lean decoder on independently generated samples, using only Python's standard library."""
from argparse import ArgumentParser
from collections import Counter
from math import comb, factorial, gcd, prod
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]


def partitions(n, start=1):
    if n == 0:
        yield ()
    for i in range(start, n + 1):
        for rest in partitions(n - i, i):
            yield (i,) + rest


def weight(cycles):
    """Permutation multiplicity times the number of invariant graphs."""
    centralizer = prod(i**m * factorial(m) for i, m in Counter(cycles).items())
    orbits = sum(i // 2 for i in cycles)
    orbits += sum(gcd(i, j) for k, i in enumerate(cycles) for j in cycles[:k])
    return (factorial(sum(cycles)) // centralizer) << orbits


def count(n):
    total = sum(weight(cycles) for cycles in partitions(n))
    answer, remainder = divmod(total, factorial(n))
    if remainder:
        raise ArithmeticError("Nonintegral Burnside average")
    return answer


def coefficients(d):
    # A cycle of length i+1 contributes i to the deficit.
    row = [0] * (2 * d + 1)
    for parts in partitions(d):
        cycles = tuple(i + 1 for i in parts)
        m = sum(cycles)
        row[m] += weight(cycles) << (d * m - comb(m, 2))
    return row


def base(d):
    return 64 * (d + 1)**2 + 2 * d**4


def samples(n):
    # Deliberately fill unused positions with ones. For the sampled
    # orders, evaluate the isolated layer without constructing N! a(N).
    data = bytearray(b"1") * base(n + 1)
    used = 0
    for d in range(1, n + 1):
        row = coefficients(d)
        width = len(row)
        length = width * (4 * d * d + 1)
        if base(d) + length > base(d + 1):
            raise ArithmeticError("Overlapping sample blocks")
        for offset in range(length):
            order = base(d) + offset
            value = sum(c * comb(order, i) for i, c in enumerate(row) if c)
            data[order] = 48 + ((value >> (offset // width)) & 1)
        used += length
    return data.decode("ascii"), used


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, nargs="?", default=6, help="largest order to check")
    args = parser.parse_args()
    if args.n < 0:
        parser.error("The order must be nonnegative")
    bits, used = samples(args.n)
    expected = [count(i) for i in range(args.n + 1)]
    source = f"""import GraphCounts.QuarticDecode
open GraphCounts.BitLayer

def sampleBits := ("{bits}".toList.map (fun c => c == '1')).toArray
def trial (n : Nat) := fromPrefix n (fun i => sampleBits[i.val]?.getD false)
def main : IO Unit := do
  let actual := (List.range {args.n + 1}).map trial
  let expected : List Nat := {expected}
  if actual != expected then
    throw (IO.userError s!"Expected {{expected}}, got {{actual}}")
  IO.println s!"Matched {{actual}} using {used} sample bits."
"""
    with TemporaryDirectory() as directory:
        path = Path(directory) / "RunDecoder.lean"
        path.write_text(source, encoding="utf-8")
        run(["lake", "env", "lean", "--run", str(path)], check=True, cwd=ROOT)


if __name__ == "__main__":
    main()
