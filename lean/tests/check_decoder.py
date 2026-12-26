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


def schedule(n, short, factored):
    used = 0
    blocks = []
    for d in range(n + 2):
        top = 4 * d * d + 1
        skip = 0
        if short or factored:
            top = min(top, d*d + 2*d + 2*d*(2*d).bit_length() + 1)
            skip = comb(d if factored else d + 1, 2)
        start = 64*(d + 1)**2 + (used if short or factored else 2*d**4)
        length = (top - skip)*(d if factored else 2*d + 1)
        blocks.append((start, length, skip))
        used += length
    return blocks


def samples(n, short, factored):
    # Deliberately fill unused positions with ones. For the sampled
    # orders, evaluate the isolated layer without constructing N! a(N).
    blocks = schedule(n, short, factored)
    data = bytearray(b"1") * blocks[-1][0]
    used = 0
    for d in range(1, n + 1):
        row = coefficients(d)
        width = d if factored else len(row)
        start, length, skip = blocks[d]
        if start + length > blocks[d + 1][0]:
            raise ArithmeticError("Overlapping sample blocks")
        for offset in range(length):
            order = start + offset
            value = sum(c * comb(order, i) for i, c in enumerate(row) if c)
            position = skip + offset // width
            if factored:
                multiplier = comb(order, d + 1)
                position += (multiplier & -multiplier).bit_length() - 1
            data[order] = 48 + ((value >> position) & 1)
        used += length
    return data.decode("ascii"), used


def tapered_samples(n):
    """Build the intervals in order, counting each pass separately."""
    data = bytearray(b"1") * 256
    used = 0
    for d in range(1, n + 1):
        row = coefficients(d)
        pad = (2*d).bit_length() - 1
        offset = comb(d+1, 2) - pad
        for t in range(d):
            # Direct upper bound on the remaining bits at this support.
            support = d+1+t
            end = d+1 + d.bit_length()*support + ((d+4)//2)*(t+1)
            width = sum(k + comb(max(2*k-d, 0), 2) < end + pad
                        for k in range(t+1, d+1))
            for h in range(0 if t == 0 else previous, end+pad):
                for _ in range(width):
                    order = len(data)
                    scale = comb(order, support)
                    shift = (scale & -scale).bit_length() - 1
                    value = sum(c * comb(order, i) for i, c in enumerate(row) if c)
                    data.append(48 + ((value >> (offset+h+shift)) & 1))
                    used += 1
            previous = end
        data.extend(b"1" * (64*(2*d+3)))
    if len(data) != used + 64*(n+2)**2:
        raise ArithmeticError("Incorrect prefix length")
    return data.decode("ascii"), used


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, nargs="?", default=6, help="largest order to check")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--taper", action="store_true", help="retire columns at their precision bound")
    mode.add_argument("--factored", action="store_true", help="use the degree-reduced schedule")
    mode.add_argument("--short", action="store_true", help="use the shorter significant-bit schedule")
    args = parser.parse_args()
    if args.n < 0:
        parser.error("The order must be nonnegative")
    bits, used = (tapered_samples(args.n) if args.taper
                  else samples(args.n, args.short, args.factored))
    module = "ShortDecode" if args.short else "QuarticDecode"
    namespace = "GraphCounts.BitLayer.Short" if args.short else "GraphCounts.BitLayer"
    if args.taper:
        module = "TaperDecode"
        namespace = "GraphCounts.BitLayer.Taper"
    elif args.factored:
        module = "FactoredDecode"
        namespace = "GraphCounts.BitLayer.Factored"
    expected = [count(i) for i in range(args.n + 1)]
    source = f"""import GraphCounts.{module}

def sampleBits := ("{bits}".toList.map (fun c => c == '1')).toArray
def trial (n : Nat) := {namespace}.fromPrefix n (fun i => sampleBits[i.val]?.getD false)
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
