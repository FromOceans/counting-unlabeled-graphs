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


def triangle_samples(n, packed):
    """One distinct order for each free bit in the column windows."""
    def base(d):
        return 64*(d+1)**2 + 3*d**4
    data = bytearray() if packed else bytearray(b"1") * base(n+1)
    seen = set()
    for d in range(1, n+1):
        row = coefficients(d)
        step = 1 << (2*d).bit_length()
        first = (base(d)//step + 1)*step
        for k in range(1, d+1):
            low = k + comb(max(2*k-d, 0), 2)
            r = d % k
            high = 1 + d.bit_length()*(d+k) + (k*(d+1)-r*(k-r))//2
            for h in range(low, high):
                order = first + h*step + d+k
                if order in seen or not base(d) <= order < base(d+1):
                    raise ArithmeticError("Invalid triangular schedule")
                seen.add(order)
                value = sum(c * comb(order, i) for i, c in enumerate(row) if c)
                digit = 48 + ((value >> (comb(d+1, 2)+h)) & 1)
                if packed:
                    data.append(digit)
                else:
                    data[order] = digit
    return data.decode("ascii"), len(seen)


def compact_samples(n):
    """Generate by runs, then serialize in (deficit, support, height) order."""
    data = bytearray()
    overhead = largest = 0
    for d in range(1, n+1):
        p = (2*d).bit_length()-1
        stride = 2 << p
        reserve = (2*p+2)*stride
        base = 64*(d+1)**2 + len(data) + overhead
        overhead += 2*d*reserve
        row = coefficients(d)
        lo, hi = {}, {}
        for k in range(1, d+1):
            s = d+k
            r = d % k
            lo[s] = k + comb(max(2*k-d, 0), 2)
            hi[s] = 1 + d.bit_length()*s + (k*(d+1)-r*(k-r))//2
            if row[s] % (1 << (comb(d+1, 2)+lo[s])) or row[s].bit_length() > comb(d+1, 2)+hi[s]:
                raise ArithmeticError("Coefficient outside the proved bounds")
        edges = sorted(set(lo.values()) | set(hi.values()))
        tickets = {}
        for j, (u, v) in enumerate(zip(edges, edges[1:])):
            live = [s for s in lo if lo[s] <= u < hi[s]]
            if not live:
                continue
            a, w = live[0], len(live)
            if live != list(range(a, a+w)):
                raise ArithmeticError("Live supports do not form an interval")
            start = base + len(tickets) + j*reserve
            page = (start + max(0, v-u-p)*w)//stride + 1
            for s in live:
                factor = comb(s, a)
                shift = (factor & -factor).bit_length()-1
                for h in range(u, v):
                    z = h+p-shift
                    if v-u < p:
                        order = (page+h-u)*stride+s
                    elif z < u+p:
                        order = (page+z-u)*stride+s
                    elif z < v:
                        order = start+(z-u-p)*w+s-a
                    else:
                        order = (page+p+h+p-v)*stride+s
                    height = h+p
                    if v-u >= p and z < v:
                        factor = comb(order, a)
                        height = z+(factor & -factor).bit_length()-1
                    if not start <= order < start+(v-u)*w+reserve or (s, h) in tickets:
                        raise ArithmeticError("Invalid compact address or duplicate ticket")
                    tickets[s, h] = (order, height-p)
        if len({order for order, _ in tickets.values()}) != len(tickets):
            raise ArithmeticError("Overlapping compact addresses")
        if min(order for order, _ in tickets.values()) <= largest:
            raise ArithmeticError("Overlapping compact layers")
        largest = max(order for order, _ in tickets.values())
        for s in lo:
            for h in range(lo[s], hi[s]):
                order, pos = tickets[s, h]
                value = sum(c * comb(order, i) for i, c in enumerate(row) if c)
                data.append(48 + ((value >> (comb(d+1, 2)+pos)) & 1))
    print(f"Largest compact order {largest}, upper endpoint {64*(n+2)**2+len(data)+overhead}.")
    return data.decode("ascii"), len(data)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, nargs="?", default=6, help="largest order to check")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--compact", action="store_true", help="use nearly consecutive graph orders")
    mode.add_argument("--packed", action="store_true", help="send only the required triangular replies")
    mode.add_argument("--triangle", action="store_true", help="match the independent-column lower bound")
    mode.add_argument("--taper", action="store_true", help="retire columns at their precision bound")
    mode.add_argument("--factored", action="store_true", help="use the degree-reduced schedule")
    mode.add_argument("--short", action="store_true", help="use the shorter significant-bit schedule")
    args = parser.parse_args()
    if args.n < 0:
        parser.error("The order must be nonnegative")
    module = "ShortDecode" if args.short else "QuarticDecode"
    namespace = "GraphCounts.BitLayer.Short" if args.short else "GraphCounts.BitLayer"
    if args.compact:
        bits, used = compact_samples(args.n)
        module = "CompactDecode"
        namespace = "GraphCounts.BitLayer.Compact"
    elif args.triangle or args.packed:
        bits, used = triangle_samples(args.n, args.packed)
        module = "TrianglePacking" if args.packed else "TriangleGraph"
        namespace = "GraphCounts.BitLayer.Triangle"
    elif args.taper:
        bits, used = tapered_samples(args.n)
        module = "TaperDecode"
        namespace = "GraphCounts.BitLayer.Taper"
    else:
        bits, used = samples(args.n, args.short, args.factored)
        if args.factored:
            module = "FactoredDecode"
            namespace = "GraphCounts.BitLayer.Factored"
    decoder = "fromAnswers" if args.packed or args.compact else "fromPrefix"
    expected = [count(i) for i in range(args.n + 1)]
    source = f"""import GraphCounts.{module}

def main (args : List String) : IO Unit := do
  let samples ← IO.FS.readBinFile args.head!
  let trial := fun (n : Nat) => {namespace}.{decoder} n (fun i => samples[i.val]? == some 49)
  let actual := (List.range {args.n + 1}).map trial
  let expected : List Nat := {expected}
  if actual != expected then
    throw (IO.userError s!"Expected {{expected}}, got {{actual}}")
  IO.println s!"Matched {{actual}} using {used} sample bits."
"""
    with TemporaryDirectory() as directory:
        path = Path(directory) / "RunDecoder.lean"
        path.write_text(source, encoding="utf-8")
        replies = Path(directory) / "samples.txt"
        replies.write_bytes(bits.encode("ascii"))
        run(["lake", "env", "lean", "--run", str(path), str(replies)], check=True, cwd=ROOT)


if __name__ == "__main__":
    main()
