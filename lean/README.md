# Lean proofs for the counting reduction

This repository formalizes the uniform truth-table reduction in [The Complexity of Counting Unlabeled Graphs](../counting-unlabeled-graphs.pdf), based on manuscript commit `a02361e`. The direct proof uses uniform single-tape machines. It has no decoder-generation, enumeration, or arithmetic-cost hypothesis.

## Main result

[TruthTable](GraphCounts/TruthTable.lean) proves `unary_truth_table` for the counting class in [UnaryCounting](GraphCounts/UnaryCounting.lean). The variants `many_truth_table` and `language_truth_table` cover fixed multitape verifiers and unary decision problems. These statements require no algorithm for graph counting.

* A single-tape machine lists all queries $0,\ldots,q(n)-1$ in unary for a fixed polynomial $q$. The self-delimiting list has exactly $q(n)^2$ bits.
* A second single-tape machine starts with the unary input and the packed answers on two tracks, using a fixed injective cell encoding. It produces the exact witness count in binary at a polynomial clock time. For $k=q(n)$ the answer track has at most $k(2k^2+3)$ bits.
* [PrefixContext](GraphCounts/PrefixContext.lean) checks that the prefix covers every required lookup. [AnswerTape](GraphCounts/AnswerTape.lean) charges the sequential computation. Correctness is stated for the true graph answers. There is no random-access primitive.

[CountingHardness](GraphCounts/CountingHardness.lean) proves `graph_implies_counting` and `graph_implies_language`. A polynomial-time exact graph counter on unary inputs gives polynomial-time witness counting and decision for every verifier in the formal unary classes. The contrapositives `counting_hardness` and `language_hardness` require a source problem outside the corresponding polynomial-time class. The variants `multitape_counting_hardness` and `multitape_language_hardness` allow verifiers on a fixed finite family of two-way infinite tapes.

[UniformReduction](GraphCounts/UniformReduction.lean) gives the proof for a single verifier. [SchemeMachine](GraphCounts/SchemeMachine.lean) compiles the filter, and the modules below perform the correction, enumeration and reconstruction. Input length is the graph order. Output is the exact binary count. The lower bound is conditional.

## Single-tape exponential-time consequences

[TapeCollapse](GraphCounts/TapeCollapse.lean) states the final results in the `WordTape` namespace. The proof uses one semi-infinite tape with one head. Its two input tracks hold a binary string $x$ and, for verification, a binary witness. Blank and zero are distinct. The machine halts with the head at cell zero and the complete answer on the output track. [ExpTapeClock](GraphCounts/ExpTapeClock.lean) gives an explicit clock $2^{d(|x|+1)}$ for a machine-dependent constant $d$. The clock depends only on the first word.

Write $K=2^{c(|x|+1)}$ for a separate fixed constant $c$. Each row specifies a class of functions or languages on binary strings.

| Lean definition | Output or acceptance condition |
| --- | --- |
| `FunctionE`, `DecisionE` | Deterministic exact binary output or a single decision bit, with an empty second input |
| [`CountingE`, `ExistsE`](GraphCounts/ExactWitnessLength.lean) | Count the accepting $K$-bit witnesses or test whether any exists |
| [`VoteE`](GraphCounts/TapeDecisionClasses.lean) | At least $2^K$ of the $2^{K+1}$ witnesses accept |
| [`HalfE`](GraphCounts/TapeDecisionClasses.lean) | Bit $K$ of the accepting count for $2K$-bit witnesses is one |

`WordTape.separation_chain` gives the implication chain below. `WordTape.exact_hardness` supplies an explicit hard language in the forward direction, the selected bit of $n!a(n)$ at the order represented by $x$.

$$
\mathrm{DecisionE}\ne\mathrm{ExistsE}
\implies \mathrm{DecisionE}\ne\mathrm{VoteE}
\implies \mathrm{DecisionE}\ne\mathrm{HalfE}
\iff a\notin\mathrm{FP}_1
\iff \mathrm{FunctionE}\ne\mathrm{CountingE}.
$$

[WordTapeEquiv](GraphCounts/WordTapeEquiv.lean) proves both simulations with time bounds. The nondeterministic classes here use deterministic verification with a witness. The proof does not identify witnesses with accepting paths of a separately defined branching machine.

## Changing the input encoding

[EncodingTransfer](GraphCounts/EncodingTransfer.lean) proves the following correspondences for every unary function $f$ and every unary language $L$. In the right column the input is a binary word $x$ and the argument is its numerical value. Noncanonical inputs are allowed, including the empty word for zero.

| Theorem in `WordTape` | Unary input | Binary input |
| --- | --- | --- |
| `function_transfer` | `UnaryFP` | `FunctionE` |
| `counting_transfer` | `UnaryCounting` | `CountingE` |
| `decision_transfer` | `UnaryP` | `DecisionE` |
| `exists_transfer` | `UnaryLanguage` | `ExistsE` |
| `half_transfer` | `UnaryMP` | `HalfE` |

[VerifierRun](GraphCounts/VerifierRun.lean) reads the control state of the simulated verifier, which may halt away from the origin. [UnaryReindex](GraphCounts/UnaryReindex.lean) proves that changing the input by any polynomial-time unary-output function preserves unary witness counting. The resulting proofs of `unary_collapse` and `unary_counting_collapse` use padding alone.

## Padding proof

[BinaryPadding](GraphCounts/BinaryPadding.lean) defines the deterministic and witness-based classes on binary words in the finite-stack model. The time parameter is $s=2^{|x|}$. Programs receive the word itself and, for verification, a second word of length $q(s)$ for a fixed natural polynomial $q$. The resource bound is polynomial in $s$. The simulations above transfer these results to single-tape machines.

[ExponentialCollapse](GraphCounts/ExponentialCollapse.lean) proves `Padding.graph_implies_sharpE` and `Padding.graph_implies_E_eq_NE`. A polynomial-time graph counter gives exact exponential-time counting of all accepting witnesses and implies equality of the deterministic and nondeterministic decision classes. The proof encodes $x$ by the unary length $n$ whose little-endian bits are $x$ followed by a high one. This preserves every bit of $x$, including zeros at the high end. [PaddedCertificate](GraphCounts/PaddedCertificate.lean) uses $q(n+1)$ slots and forces the unused suffix to zero. Each accepting witness has exactly one extension.

[RankWitness](GraphCounts/RankWitness.lean) proves the equivalences `graph_iff_FP_eq_counting`, `graph_iff_FE_eq_SharpE` and `counting_collapse_iff` in the `Padding` namespace.

$$
a \in \mathrm{FP}_1 \quad\Longleftrightarrow\quad
\mathrm{FP}_1 = \#\mathrm{P}_1 \quad\Longleftrightarrow\quad
\mathrm{FE} = \#\mathrm{E}.
$$

For the converse, [ExponentialEquivalence](GraphCounts/ExponentialEquivalence.lean) puts the function $x\mapsto n!a(n)$ for $n=\operatorname{value}(x)$ in the binary counting class. [LiftCertificate](GraphCounts/LiftCertificate.lean) checks the first $2n^2$ bits of a $2s^2$-bit witness and requires a zero suffix. On canonical numerals [BinaryValue](GraphCounts/BinaryValue.lean) gives $s\le 2n+1$, so a deterministic exponential-time evaluation yields the unary result after division by $n!$. In both models a deterministic output $m$ is itself a witness count. Use a fixed width bounding the output length and accept precisely the numerals smaller than $m$. The equivalences leave open whether the classes coincide.

## Decision characterizations

[DecisionBits](GraphCounts/DecisionBits.lean), [MiddleBit](GraphCounts/MiddleBit.lean) and [ThresholdDecision](GraphCounts/ThresholdDecision.lean) prove the following statements for the classes defined in this library. The bit positions start at zero.

$$
a\in\mathrm{FP}_1
\quad\Longleftrightarrow\quad \mathrm{P}_1=\mathrm{MP}_1
\quad\Longleftrightarrow\quad \mathrm{E}=\mathrm{MiddleE}.
$$

$$
\mathrm{E}\subseteq \mathrm{NE}\subseteq \mathrm{MajorityE}
\subseteq \mathrm{MiddleE}=\mathrm{BitE}.
$$

* `BitE` tests a uniformly computed bit of an exponential witness count. The index is produced in unary. In `MiddleE` the verifier has exactly $2k$ witness bits and the tested position is always $k$, where $k$ is a fixed polynomial in $s=2^{|x|}$.
* Given a count $m$ on $q$ bits and a desired position $j\le p$, take $k=q+p$. Append $q+2p$ bits encoding any integer below $2^{k-j}$. The new count is $m2^{k-j}$, whose bit $k$ is the original bit $j$. [SplitWitness](GraphCounts/SplitWitness.lean) proves the product rule and charges the block reads.
* `MajorityE` accepts ties. It coincides with comparison against any uniformly computed threshold $1\le t\le 2^q$. A final tag bit selects the original verifier or a block accepting $2^q-t$ strings. The sum $m+2^q-t$ reaches half the enlarged witness space exactly when $m\ge t$, and is always below $2^{q+1}$. Taking $t=1$ covers existential acceptance.

Thus $\mathrm{E}\ne\mathrm{NE}$ implies $\mathrm{E}\ne\mathrm{MajorityE}$, which implies $\mathrm{E}\ne\mathrm{MiddleE}$. The last separation is necessary and sufficient for superpolynomial graph counting by `Padding.middle_hardness_iff`. No strictness of the inclusions or separation is assumed in the equivalence. The middle bit concerns a transformed verifier. It does not fix the position of the queried bit of the graph sequence itself.

## Direct histogram enumeration

[UniformFamilies](GraphCounts/UniformFamilies.lean) proves `families_large` from the graph counting hypothesis and uniform access to the group sizes, target statistics and correction factor. It removes the coordinate scan hypothesis of `Scan.families`. [CoordinateCube](GraphCounts/CoordinateCube.lean) splits off a fresh key by a bijection. [CubeMachine](GraphCounts/CubeMachine.lean) compiles the resulting two loops and skips keys that occur later. The candidate list has fixed length, while the number of distinct keys may vary with the input.

## Target enumeration

[BoxMachine](GraphCounts/BoxMachine.lean) proves `accepted_large`. The target sum needs only a uniform test, the correction factor, the box bound and the graph counting hypothesis. [TriangleBox](GraphCounts/TriangleBox.lean) uses a bijection with three vectors and the upper triangle including the diagonal. For $k$ groups and bound $r$, only $k(k+1)/2$ independent matrix entries range over $0,\ldots,r^2$. Rejected targets contribute zero, so the computation never ranks accepted targets.

## Prime bands and correction

[BandMachine](GraphCounts/BandMachine.lean) matches the precise pair chosen by the ordered prime-band search, including the fallback on a failed search. [CorrectionMachine](GraphCounts/CorrectionMachine.lean) proves `correction_large`. Auxiliary groups use products of prime prefixes. For a relation with schema $S$ and domain size $m$, the product of all row codes is the product of the coordinate bands raised to $m^{|S|-1}$, with natural subtraction. This includes the empty schema.

## Converse and equivalence

[CountingEquivalence](GraphCounts/CountingEquivalence.lean) proves `graph_iff_unary_counting`. Exact graph counting is polynomial time if and only if every function in `UnaryCounting` is polynomial time. Equivalently, `graph_hard_iff` states that superpolynomial hardness of graph counting is equivalent to the existence of a hard unary counting function.

[PairMachine](GraphCounts/PairMachine.lean) proves `PairCert.scaled_counting` for $n!a(n)$. The witness has exactly $2n^2$ bits. They encode a permutation matrix and a symmetric adjacency matrix with zero diagonal. The check requires a total relation preserving equality in both directions, which makes it a permutation. It must also preserve the adjacency relation. [WitnessValidity](GraphCounts/WitnessValidity.lean) gives the bijection, including the empty graph. The final transducer divides by $n!$. This argument leaves membership of $a(n)$ itself in the unary counting class undecided.

## Completeness of the scaled sequence

[ScaledComplete](GraphCounts/ScaledComplete.lean) proves `pairs_complete`. The sequence $b(n)=n!a(n)$ belongs to the unary counting class and is complete for it under polynomial-time truth-table reductions. The queries form a prefix. Its packed answers for orders below $k$ occupy at most $k(4k^2+3)$ bits. Each lookup divides by the corresponding factorial in the postprocessor. No closure of the counting class under exact division is used.

## Direct exact and modular algorithms

[OrderCount](GraphCounts/OrderCount.lean) gives executable functions with unconditional correctness proofs `OnePass.count_ok` and `OnePass.countMod_ok`. After building, the following file can be run with `lake env lean --run Example.lean`.

```lean
import GraphCounts.OrderCount
open GraphCounts.BitLayer.OnePass

def main : IO Unit := do
  IO.println (count 10)
  IO.println (countMod 30 998244353)
```

At fixed remaining size $s$, the algorithm chooses the multiplicity $r$ of the next length $i$, including length one. For each future length $j$ it adds $r\gcd(i,j)$ to the stored sum and discards coordinates exceeding the remaining size. Two suffix problems with equal keys share a cached answer. Reducing the numerator modulo $n!m$ and then dividing by $n!$ works even for noninvertible factorials. The implementation uses $m=0$ for exact arithmetic. These theorems concern values. The asymptotic time bound is separate.

`python3 -B tests/check_order.py 35` compares direct Burnside enumeration with the Lean numerator, exact output and residues at 1, 2, 6, 97, 998244353 and 1000000007, including order zero. At order 30 the one-pass algorithm cached 2,303 entries. [BulkDirect](GraphCounts/BulkDirect.lean) proves a second exact algorithm via the deficit layers, with 214,225 entries on this example.

### Bounding the number of gcd vectors

[PrimeWidth](GraphCounts/PrimeWidth.lean) proves `Cut.width`. For a boundary prime word $q$, consider histories with total size at most $n$ whose words are strictly larger than $q$ in decreasing prime-factor order. They yield at most
$$
(n+2)^{\lfloor n/(X+1)\rfloor}(n+1)^{2D(X)(|q|+1)}
$$
different vectors of gcd sums on positive lengths with words at most $q$. Here $D(X)$ counts positive $t\le X$ such that $pt\le X$ for every prime divisor $p$ of $t$.

Record each length above $X$ separately. For the others, at each depth store two histograms of products after deleting the leading prime. One covers all surviving words and one covers only those whose leading prime exceeds the boundary prime. Only tied words continue. [PrimeSketch](GraphCounts/PrimeSketch.lean) proves that equal descriptions give equal evaluations. The state description requires $O((1+n/X)\log n + D(X)\log^2 n)$ bits when $|q|=O(\log n)$. This bound concerns distinct future vectors. The implementation stores the vectors themselves.

[PrimeStates](GraphCounts/PrimeStates.lean) proves `Cut.states_bound` for the concrete order. For a menu with parameter $B$ split as $P$ followed by a nonempty suffix, any finite collection of histories supported on $P$ with size at most $n$ produces at most
$$
(n+2)^{\lfloor n/(X+1)\rfloor}(n+1)^{2D(X)\,\mathrm{bitlength}(B+4)+5}
$$
distinct pairs of remaining size and clipped vector. The extra five coordinates cover lengths one through four and the remaining size. After the menu only length one remains, giving at most $(n+1)^2$ states directly. The full count uses $B=n$. Write $W$ for this bound with $B=n$.

[OrderReach](GraphCounts/OrderReach.lean) recovers a prefix history for every key inserted by the executable traversal. [OrderMemory](GraphCounts/OrderMemory.lean) proves that its final hash map has size $M\le(n+3)W+(n+1)^2$. [OrderCharge](GraphCounts/OrderCharge.lean) proves an identity for arbitrary costs assigned to cache misses. A pending key cannot be inserted by its descendants, whose suffixes are strictly shorter. Each miss contributes exactly one new key. [OrderWork](GraphCounts/OrderWork.lean) therefore gives the exact number of calls, including hits and terminal calls,
$$
1+\sum_{(i::I,s,G)\text{ in cache}} (1+\lfloor s/i\rfloor)\le 1+(n+1)M.
$$
The Python test independently counts keys and calls by breadth-first enumeration. For example, order 30 makes 6,946 calls. These are counts of recursive operations. The cost of arithmetic, list operations and hash table access remains separate.

### One full histogram suffices

Let $P(t)$ denote the largest prime factor, with $P(1)=1$. Write $D_2(X)$ for the number of positive $t$ with $tP(t)^2\le X$. [PrimeSavings](GraphCounts/PrimeSavings.lean) proves that the bounds for both the cache and the calls also hold with
$$
W'=(n+2)^{\lfloor n/(X+1)\rfloor}
(n+1)^{D(X)+(1+2\,\mathrm{bitlength}(n+4))D_2(X)+5}.
$$
After matching a leading prime, every tail product $t$ has two preceding factors at least $P(t)$. This accounts for the smaller tables. At the root, suppose the boundary and the query both start with $p$. For a tied word $pu$, the shared histogram returns $\gcd(u,pv)$ where $v$ is the query tail. Recursion supplies the sum of $\gcd(u,v)$ over ties. Those two gcds coincide unless $u$ itself starts with $p$. [PrimeRepeat](GraphCounts/PrimeRepeat.lean) corrects just these exceptions from a smaller table.

[PrimeLift](GraphCounts/PrimeLift.lean) proves the finite estimate
$$
D_2(X)\le \Psi(X,Y)+D(X)\,\mathrm{bitlength}(X)/\pi(Y) \qquad(Y\ge 2)
$$
where $\Psi$ counts positive integers through $X$ with all prime factors at most $Y$. Multiply each nonsmooth deep index by any prime up to $Y$. Every product is an ordinary index with at most $\mathrm{bitlength}(X)$ preimages.

For clarity, the asymptotic argument that follows is analytic. Take $Y=\lfloor(\log X)^4\rfloor$. Rankin's bound with exponent $7/8$ gives $\Psi(X,Y)\le X^{7/8}\exp(O(Y^{1/8}))$ by bounding the logarithm of the Euler product by a constant times $\sum_{j\le Y}j^{-7/8}$. Products of nine primes at most $X^{1/10}$ give $D(X)\gg X^{9/10}/(\log X)^9$ by unique factorization and the prime number theorem. Thus $D_2(X)\log X=o(D(X))$. For $\log X=\Theta(\log n)$, the new exponent on $n+1$ is $(1+o(1))D(X)$.

### Smooth partitions give a cache lower bound

[OrderComplete](GraphCounts/OrderComplete.lean) proves the converse of reachability. The final keys consist of **all** states at nonempty suffixes induced by histories of weight at most $n$ on the processed prefix. Both the set of keys and the number of calls are independent of the modulus, including zero.

[PrimeLower](GraphCounts/PrimeLower.lean) proves the following unconditional lower bound for this traversal. For any prime $p\ge5$, the cache size is at least the number of multisets of positive integers $t$ whose prime factors are all below $p$, with
$$
(p+1)\sum_t t h_t\le n
$$
where $h_t$ is the multiplicity of $t$. At the cut just after the $p$ block, use $h_t$ cycles of length $pt$. The remaining size covers every $t$ in the support. For those test lengths $j$, the interaction uses $\gcd(pt,j)=\gcd(t,j)$. [PrimeSeparate](GraphCounts/PrimeSeparate.lean) proves that the gcd sums on the union of two supports determine the multiset. This lower bound applies to this order and traversal.

Run `python3 -B tests/check_width.py 90` to check distinct clipped rows, a projection identity for each pair of lengths, and the corresponding square submatrices of the cycle tensor. For each total weight $b$, pair rows $pt$ with columns $t$ padded by $n-(p+1)b$ fixed points. Different weights give zero off-block entries. Full rank modulo 1000000007 certifies rational nonsingularity of the tested blocks. The test through order 90 checks 3,764 blocks and 16,564 rows.

### A partition bound for the upper estimate

Write $A_p^+(n)$ for the number of multisets of positive integers with prime factors at most $p$ and total sum at most $n/p$. Let $A^+(n)$ be the maximum over integers $1\le p\le n+4$. [PrimeUpper](GraphCounts/PrimeUpper.lean) proves the cache and call bounds above with
$$
W''=A^+(n) (n+2)^{\lfloor n/(X+1)\rfloor}
(n+1)^{(1+2\,\mathrm{bitlength}(n+4))D_2(X)+5}.
$$
[PrimeProject](GraphCounts/PrimeProject.lean) replaces the first histogram by a partition. At a cut starting with prime $p$, delete the first factor of each short processed length and then every factor above $p$. The deletions after the first do not change gcds with future lengths above four. Each remaining product $t$ has consumed at least $pt$ points. The smaller tables still handle ties. This bound leaves $X$ free and uses it only in the error factor.

### The same main term on both sides

Let $A(n)$ maximize the number of multisets of total sum at most $n/p$ with prime factors **strictly** below $p$, over primes $5\le p\le n+5$. Primes above $n$ contribute just the empty multiset. Put
$$
C(n,X)=(n+2)^{\lfloor n/(X+1)\rfloor}(n+1)^{D_2(X)},\qquad
H(n,X)=C(4n,X)(n+2)^{\lfloor n/(X+1)\rfloor}
(n+1)^{(1+2\,\mathrm{bitlength}(n+4))D_2(X)+5}.
$$
[PrimeSandwich](GraphCounts/PrimeSandwich.lean) proves
$$
A(n)\le(n+1)M,\qquad M\le(n+3)A(n)H(n,X)+(n+1)^2
$$
for every $X$, along with the corresponding bounds for calls. For the lower bound, [PrimeMaximum](GraphCounts/PrimeMaximum.lean) sets aside the largest part. The released weight covers the largest remaining test length. For the upper bound, remove a factor $p$ from every part divisible by the boundary prime $p$. Each residual now costs at least $p^2$ times its value. [PrimeSquare](GraphCounts/PrimeSquare.lean) encodes this exceptional multiset separately.

[PrimeCube](GraphCounts/PrimeCube.lean) proves $M\ge 2^k$ whenever $k\ge4$ and $n\ge(k+1)^3$. A prime between $k$ and $2k$ allows every subset of the first $k$ positive integers as a witness. [PrimeGrowth](GraphCounts/PrimeGrowth.lean) therefore rules out a polynomial call bound for this particular traversal even when the modulus depends on $n$. General algorithms are outside this lower bound.

### Rational ranks at the cuts

For disjoint menus $P,J$ on the two sides of a cut, [PrimeRank](GraphCounts/PrimeRank.lean) defines `flat` on multisets supported on each side with weight at most $n$. Its entry is $n!2^{E}/z$ for combined weight $n$ and zero otherwise. Write $R$ for the largest rational rank and $U$ for the sum of ranks over the cuts with nonempty suffix, including the initial cut. [PrimeRankBridge](GraphCounts/PrimeRankBridge.lean) proves `rank_sandwich` for every $n,m,X$, with the same $C(n,X)$ and $H(n,X)$ as above.

$$
A(n)\le(n+1)R C(n,X),\qquad R\le U\le M\le(n+3)A(n)H(n,X)+(n+1)^2.
$$

* [PrimeRankSum](GraphCounts/PrimeRankSum.lean) charges each cut to its own set of cache keys. Two histories with the same key differ only by a row factor on every feasible continuation.
* [PrimeRankLower](GraphCounts/PrimeRankLower.lean) uses all smooth multisets of weight at most $n/(p+1)$ at the cut after the $p$ block. Padding columns with fixed points makes distinct weights separate into blocks. To pass from $n/p$ to $n/(p+1)$, record one part crossing the smaller budget. The other discarded parts have total weight at most $n/p^2$.
* [PrimeNewton](GraphCounts/PrimeNewton.lean) and [PrimeStrict](GraphCounts/PrimeStrict.lean) prove strict positivity using a finite expansion over the rationals. Applying it to divisor counts in [PrimeGram](GraphCounts/PrimeGram.lean) proves nonsingularity for every block. The modular test above provides a separate small-instance check.

These ranks measure the cost of representing the cycle tensor across the cuts. The scalar sum can have other algorithms.

### Lower bounds for every order of the lengths

[PrimeGridSharp](GraphCounts/PrimeGridSharp.lean) proves `all_orders_sharp` over the rationals. The order $L$ can be **any** duplicate-free list containing $1,\ldots,n$. Write $R_L$ for the largest flattening rank over its cuts. Suppose $2^D\le n$, let $\lambda$ denote bit length, and set
$$
t=\lambda(D)+\lambda(\lambda(D)), \qquad k=\lfloor\sqrt{D/t}\rfloor.
$$
For $\lambda(D)\ge 32$ there exists an integer $a$ with
$$
R_L\ge 2^{2^a}, \qquad D\le 2a+\lfloor\sqrt{Dt}\rfloor+40k.
$$
The witness depends only on $D$. A successful certificate from [PrimeGridPlan](GraphCounts/PrimeGridPlan.lean) is valid at any size. This example returns `[some 64, some 387, some 1827]`.

```lean
import GraphCounts.PrimeGridPlan
open GraphCounts.BitLayer.OnePass.Cut
#eval [256,1024,4096].map gridPlan
```

Choose a product grid with disjoint prime sets $I_i$ as axes. Each point labels a length by multiplying its coordinates. Every order has a cut putting at least a third of the labels on either side. Along paths that change one coordinate at a time, count transitions across the cut. Fixing a step, its old coordinate and the complementary tuple leaves many pairs $at,bt$ across the cut with the same two primes $a,b$. The residual products avoid both primes, so $\gcd(at,bu)=\gcd(t,u)$.

[PrimeGridCut](GraphCounts/PrimeGridCut.lean) applies to any bipartition. For a grid of $V$ points, products bounded by $W$, and $2mW\le n$, a balanced cut has rank at least $2^m$ whenever $9m\sum_i |I_i|< V$. [PrimePairPack](GraphCounts/PrimePairPack.lean) uses every subset of $m$ residual products. Padding on the side containing length one separates different weights into independent blocks.

The bound concerns the entire cycle tensor. A lower bound for evaluating its sum would require a further argument. The independent width test also exhausts the 254 nontrivial colorings of each of two eight-point grids, checks both padding orientations and tests minors of dimension up to 16.

### Arbitrary binary trees and correctness on partitions alone

[PrimeTree](GraphCounts/PrimeTree.lean) models a tree in which each length occurs once, a leaf returns an arbitrary rational vector from its multiplicity, and each internal node applies an arbitrary bilinear map to the two child vectors. A linear functional reads the root. The common vector dimension is $w$. Trees, tables and maps can depend on $n$.

[PrimeTreeSharp](GraphCounts/PrimeTreeSharp.lean) proves the same lower estimate for $w$, using the $D,t,k,a$ above. In `tree_sharp` the network realizes the entire tensor and $2^{2^a}\le w$. In `promised_sharp` only the weights of valid partitions of $n$ are prescribed, and $2^{2^a}\le(n+1)w$. [PrimeTreePromise](GraphCounts/PrimeTreePromise.lean) adds a tag for the left weight so incompatible pairs contribute zero. [PrimeTreeCut](GraphCounts/PrimeTreeCut.lean) finds a balanced subtree and applies the same grid inequality. These statements do not assume that the network follows a fixed order, or that the tables can be constructed efficiently.

### Matching finite estimates for the best order and the running algorithm

[PrimeOptimal](GraphCounts/PrimeOptimal.lean) proves `optimal_scale`. Write $R_*$ for the minimum over permutations of the menu, $R$ for the rank width of the prime order, $M$ for the number of stored keys and $C$ for the number of calls, including hits. Use $t,k$ as above. If $2^D\le n\le 2^{D+1}$ and $\lambda(D)\ge64$, there exist $a,b$ such that, for every fixed choice of modulus,

$$
2^{2^a}\le R_*\le R\le M\le C\le 2^{2^b},
\qquad
D-40k\le 2a+\lfloor\sqrt{Dt}\rfloor,\qquad
2b+\lfloor\sqrt{Dt}\rfloor\le D+90k.
$$

In particular, `calls_vs_optimum` gives $C\le R_*^{2^{65k}}$. These are counts of calls and keys. Costs of dictionary operations are separate.

[PrimeWindowBound](GraphCounts/PrimeWindowBound.lean) proves a general upper certificate for $n\le 2^{2d}$ and $0\le b\le d$. Choose any $q\ge1$ and set
$$
F(d,q)=2\left(1+8\lambda(2d)+32(\lfloor 2^q/q\rfloor+1)\right).
$$
Then $b+4q+F(d,q)\le\lfloor\sqrt{qd}\rfloor$ implies $C\le 2^{14(2d+3)^3 2^{d-b}}$. [PrimeWindowSharp](GraphCounts/PrimeWindowSharp.lean) takes $d=\lfloor D/2\rfloor+1$ and $q=\lfloor t/2\rfloor-8$. To see the source of the division by $q$, give each distinct prime factor in $(2^{(j-1)e},2^{je}]$ weight $2^j$. On all windows after the first, the reciprocal prime sum is at most $4/(j-1)$. [PrimeWindows](GraphCounts/PrimeWindows.lean) controls the total weighted sum and [PrimeEuler](GraphCounts/PrimeEuler.lean) converts it into a moment estimate. The earlier factorial certificate below remains available.

### Pointwise approximation on partitions

[PrimeWireSharp](GraphCounts/PrimeWireSharp.lean) proves `wire_scale` for the least rational read-once binary tree width $w$ attaining approximation factor $2^{\lfloor n^2/u\rfloor}$ on every valid partition. It also proves that this minimum is attained. Let $2^D\le u\le 2^{D+1}$, $u\le n$, $\lambda(D)\ge64$, $t=\lambda(D)+\lambda(\lambda(D))$ and $k=\lfloor\sqrt{D/t}\rfloor$. There are integers $a,b$ with
$$
2^{2^a}\le w\le 2^{2^b},\qquad
D\le 2a+\lfloor\sqrt{Dt}\rfloor+43k,\qquad
2b+\lfloor\sqrt{Dt}\rfloor\le D+100k.
$$
Both bounds are uniform in $n$. The lower bound [PrimeMatchSharp](GraphCounts/PrimeMatchSharp.lean) also works for $\lambda(D)\ge32$ and $2^D\le u\le n$. At $u=n$ the error factor is $2^n$.

If $at$ and $bt$ are separated, the shorter length $t$ is opposite at least one of them. Choose a common orientation and replace the other length by copies of $t$ of the same total weight. This restores the missing prime in the distance estimate. Work inside a single original weight class so that every matrix entry is a legal partition, even when $n$ is arbitrarily large compared with $u$.

[PrimeRoundPlan](GraphCounts/PrimeRoundPlan.lean) proves `approximation_exists` for every $1\le u\le n$. One binary hierarchy works simultaneously for every partition of $n$. For $S=2u$ the retained lengths have height at most $\lambda(S)(\lambda(S)+1)$, counting vertices. Larger lengths retain their within-length factors. The exponent loss from rounding plus omitted cross terms is at most $3n^2/(8u)$ by [PrimeRoundTotal](GraphCounts/PrimeRoundTotal.lean). This proves the accuracy of the recursion.
For the upper bound let $H=\lambda(S)(\lambda(S)+1)$, let $h\le H$ be the actual height and put $Q=32hu$. At each node a mass index has at most $4S+1$ values. For each strict ancestor one vector is stored. Dividing entries by their common step gives a smooth partition of bounded weight. By [PrimeRoundMessage](GraphCounts/PrimeRoundMessage.lean) the number of messages is at most
$$
(4S+1)\,\mathrm{principal}\bigl(16Q(\lambda(S)+1)\bigr)^H.
$$
[PrimeWireTree](GraphCounts/PrimeWireTree.lean) encodes a message by a basis vector, with its rational coefficient carrying the local weight. A bilinear gate reads the two children, evaluates the current cross term and rounds the remaining coordinates for the parent. [PrimeWireUpper](GraphCounts/PrimeWireUpper.lean) adds the scalar leaves and verifies the output using the same `ApproxPartitions` predicate as the lower bound. [PrimeWireBudget](GraphCounts/PrimeWireBudget.lean) bounds the displayed width using the exact algorithm at dyadic parameter $D+4\lambda(D)$.

**Requiring zeros at other weights.** Write $w_0$ for the least width with this additional requirement. [PrimeMaskedSharp](GraphCounts/PrimeMaskedSharp.lean) proves `masked_scale`. For $2^{D+2}\le u\le\min(n,2^{D+3})$ and $\lambda(D)\ge64$, there are $a,b$ such that
$$
n\,2^{2^a}\le w_0\le n\,2^{2^b},\qquad
D\le 2a+\lfloor\sqrt{Dt}\rfloor+44k,\qquad
2b+\lfloor\sqrt{Dt}\rfloor\le D+102k.
$$
[PrimeTagTree](GraphCounts/PrimeTagTree.lean) turns any width $w$ tree into one of width $(n+1)w$ using a truncated convolution of partial weights. Conversely [PrimeShiftSlice](GraphCounts/PrimeShiftSlice.lean) translates a fixed-weight rectangle by padding one side with a short length and the other side with ones. Cross-block weights miss $n$, forcing exact zeros. Each block changes by row and column scalings only. Their ranks add, and the complementary weight classes can reuse the same coordinates after taking the smallest block. This bounds $w_0/n$ on the double logarithm scale. It leaves the precise ratio $w_0/w$ open.

The independent test in [check_width.py](tests/check_width.py) checks rounding and truncation separately on 1,346 inputs including 240 large-multiplicity stress tests.

[PrimeRobust](GraphCounts/PrimeRobust.lean) proves `robust_sharp`. Suppose $2^D\le n$ and $\lambda(D)\ge32$, with $t=\lambda(D)+\lambda(\lambda(D))$ and $k=\lfloor\sqrt{D/t}\rfloor$. There is an integer $a$ with
$$
D\le 2a+\lfloor\sqrt{Dt}\rfloor+40k.
$$
Set $m=2^a$ and $F=2^m$. Consider any rational binary contraction tree of width $w$ with one leaf per length and arbitrary bilinear gates. If its output $Y$ satisfies $T/F\le Y\le FT$ on **every** partition of $n$, then
$$
(n+1)w\ge F.
$$
The tree may output anything at other weights. The same $F$ works for all trees at this $n$. This is a pointwise requirement on the Burnside terms. A scalar approximation to their sum has no such requirement.

For two distinct residual histograms, take the largest length where their multiplicities differ. Counts of multiples differ there too. The squared divisor distance therefore exceeds or equals the totient of that length. In the dyadic grid, each prime minus one bounds its axis size from above, so the residual totient is greater than $9m$. After scaling out the row and column factors, split each diagonal exponent into its floor and ceiling halves. Even with maximum off-diagonal entries and minimum diagonal entries the resulting matrix is strictly diagonally dominant. The finite test in [check_width.py](tests/check_width.py) exercises this comparison on 128 subsets with 48 nonzero off-diagonals, including equal-weight subsets of different sizes.

The stronger result `coded_sharp` takes any integer $r$ with $5r\le m$. If the error factor is $2^{mr}$, then $(n+1)w\ge2^r$. For example $r=\lfloor m/5\rfloor$ makes the allowed logarithmic error quadratic in $m$.

The idea is to select subsets by their **divisor parities**. At each residual length record the parity of the number of selected multiples. This is a bijection by the same largest-difference argument, even if some residual lengths divide others. A maximal binary code of distance greater than $r$ covers the cube with balls of radius $r$. Such a ball has size at most $4^m/3^{m-r}\le2^{m-r}$. Retain $2^r$ codewords. At least $r+1$ coordinates contribute to the squared distance of every pair. [PrimeCodeParity](GraphCounts/PrimeCodeParity.lean) and [PrimeCodeGap](GraphCounts/PrimeCodeGap.lean) prove the change of coordinates and the accumulated gap.

[PrimeErrorScale](GraphCounts/PrimeErrorScale.lean) proves `large_error_sharp`. Under the same hypotheses on $D,n$, there are integers $r,b$ with
$$
D\le 2r+\lfloor\sqrt{Dt}\rfloor+41k,\qquad
2D\le 2b+\lfloor\sqrt{Dt}\rfloor+55k.
$$
A pointwise factor $2^{2^b}$ still forces $(n+1)w\ge 2^{2^r}$. In the code argument the separation can use the actual lower endpoints of the prime intervals. The product loses only one bit per remaining coordinate compared to the product of upper endpoints. Counting the primes would lose the density factor on every axis.

### Approximating the terms by sums of products

[PrimeCPScale](GraphCounts/PrimeCPScale.lean) proves `product_width`, the matching upper and lower bounds in one statement. For absolute positive constants $A,B$ and all sufficiently large integers $u\le n$, the least number $s$ of products needed for a factor $2^{\lfloor n^2/u\rfloor}$ satisfies
$$
2^{\lfloor \lfloor\sqrt u\rfloor/A\rfloor}\le s\le 2^{B\lfloor\sqrt u\rfloor}.
$$
The upper factors are nonnegative rational numbers. The lower bound allows arbitrary rational factors including negative ones. Each summand has one factor per length, depending only on the multiplicity of that length. The guarantee applies to every partition separately. There is no condition on inputs of other weights.

**When other weights must give zero**, the role of signs changes. [PrimePositiveExact](GraphCounts/PrimePositiveExact.lean) proves that nonnegative products need exactly $p(n)$ terms for $n\ge1$, at any finite multiplicative tolerance. If one term were positive on two different partitions, changing just one multiplicity would make that term positive at an illegal weight. Conversely a point indicator for each partition is enough.

For signed rational products [PrimeSignedScale](GraphCounts/PrimeSignedScale.lean) proves `signed_width`. At the same precision and uniformly for large $u\le n$, the least term count $s_0$ satisfies
$$
n\,2^{\lfloor\lfloor\sqrt u\rfloor/A\rfloor}\le s_0\le(n^2+1)2^{B\lfloor\sqrt u\rfloor}
$$
for positive absolute constants. [PrimeSignedCut](GraphCounts/PrimeSignedCut.lean) shifts the even and odd sides by twos and ones. [PrimeWeightFilter](GraphCounts/PrimeWeightFilter.lean) first sets each factor to zero when its coordinate alone exceeds weight $n$. The remaining weight is at most $n^2$. Interpolating a monomial at $n^2+1$ rational points extracts the coefficient of degree $n$ exactly.

**A lower bound from support alone.** [PrimeSupportScale](GraphCounts/PrimeSupportScale.lean) proves `boundary_scale`, `signed_support_bounds` and `weight_cost`. If $n\ge2048$, any rational sum of $s$ products that is nonzero at weight $n$ and zero above $n$ obeys
$$
n^2\le 128(\lambda(n)-2)^2 s.
$$
Values below weight $n$ are unrestricted. Together with interpolation this determines the signed product complexity of testing weight alone up to a squared logarithm.

Reserve length one. A group of lengths with $b$ distinct attainable positive weights up to $n$ gives $b$ independent vectors of local product values. Completing each assignment by ones produces a triangular matrix with nonzero diagonal. Subtract a combination of those vectors from the empty assignment to eliminate at least $b$ terms. The correction vanishes at every remaining weight at least $n$. [PrimePeel](GraphCounts/PrimePeel.lean) proves this invariant. [PrimeFreshBits](GraphCounts/PrimeFreshBits.lean) builds each group using length pairs of differences $1,2,4,\ldots$ outside all earlier groups. [PrimePeelBound](GraphCounts/PrimePeelBound.lean) repeats the argument, giving $s\ge1+g2^r$ whenever $r\ge1$ and $r(4rg+2)+2^r\le n$.

**Small absolute errors in the weight test.** [PrimeBorderRank](GraphCounts/PrimeBorderRank.lean) proves `weight_border`. For every $n\ge1$ and rational $0<\varepsilon\le 1/(n+1)$, the minimum number of signed products approximating $\mathbf{1}_{\sum i m_i=n}$ within $\varepsilon$ on *all* inputs is exactly $n$. The construction is exact on and below weight $n$. After isolating length one, the remaining weight cannot equal one. Interpolate on the $n$ possible weights $0,2,3,\ldots,n$ and damp larger weights by a rational scale. For the lower bound, completing each of those weights with ones gives a perturbed identity.

[PrimeBorderPositive](GraphCounts/PrimeBorderPositive.lean) proves `positive_stable`. If $0\le\varepsilon<1/p(n)$, nonnegative products still require $p(n)$ terms. Exchanging one differing multiplicity between two partitions creates two illegal weights and preserves the product of the two evaluations of each summand. No single nonnegative summand can exceed $\varepsilon$ on both partitions.

**Cancellation at the minimum.** [PrimeCancellation](GraphCounts/PrimeCancellation.lean) proves that for $n\ge8$, $0<16n^3\varepsilon\le1$, any such expansion with $n$ signed terms has an input consisting of $n\bmod 8$ ones where the absolute output is at most $\varepsilon$, yet the sum of absolute contributions is at least
$$\frac{1}{2(6n^3\varepsilon)^{\lfloor n/8\rfloor}}.$$
Varying the multiplicity of four produces two matrices close to the identity and a shift. Their ratio diagonalizes in the given product basis. Its squared trace moment controls the eigenvalues, while its iterates still move the first column almost intact. The conclusion concerns cancellation inside this representation. It gives no running-time bound for scalar counting.

**Sharp cost for powers.** [PrimePowerSharp](GraphCounts/PrimePowerSharp.lean) determines the optimal worst-case sum of absolute contributions for fixed $n\ge4$ as $\Theta_n(\varepsilon^{-n/2})$ in the following class. Each of the $n$ terms has a node $x_r$ with $f_{ri}(k)=f_{ri}(0)x_r^{ik}$ whenever $i\ge2$ and $ik\le n$. The factor at one is free. For $0<n\varepsilon\le1/4$, the empty input alone forces cost at least $(1-\varepsilon)/(3n\varepsilon)^{n/2}$. Translating the table by two gives a matrix similar to the diagonal of squared nodes, whose trace is at most $3n\varepsilon$. For the upper bound use zero and $n-1$ distinct nonzero rational nodes summing to zero. This makes the weight $n+1$ error vanish, so the scale can be of order $\sqrt{\varepsilon}$ for fixed $n$. The independent [test](tests/check_width.py) solves the moment systems for orders 3 through 14 by rational elimination and checks 9,119 pairs of weights, including the leading error and the scaling of the empty input.

**Nonnegative stability.** [PrimeLinearStability](GraphCounts/PrimeLinearStability.lean) improves the sufficient condition for needing exactly $p(n)$ products to $(6n+1)\varepsilon<1$. Weight a replacement of multiplicity $x$ by $y$ by $\sqrt{\max(1,x)/\max(1,y)}$. These weights sum to at most $6n$ over all changes in one coordinate within the local limits. Each partition has a term exceeding all weighted replacements, and exchanging a coordinate shows these terms must be distinct.

[PrimeConstantError](GraphCounts/PrimeConstantError.lean) proves the lower bound $[2(1-\varepsilon)]^d$ for $n\ge1$, $0\le\varepsilon<1$ and $d(d+3)\le2n$. Take all subsets of lengths $2,\ldots,d+1$ and pad with ones. Normalizing the two binary values in each factor gives a product distribution. A flip average forces some distribution to give each word mass at least $(1-\varepsilon)^d$. Thus every fixed error below one half requires exponentially many products in $\sqrt n$.

**Saving one term.** [PrimeStarDrop](GraphCounts/PrimeStarDrop.lean) gives a rational construction with exactly $p(n)-1$ terms at error $1/(1+\lfloor\sqrt{n-1}\rfloor)$ for $n\ge2$. Share the all-ones partition between $n-1$ products, pairing it with each partition with one longer cycle. Each product leaks at just two other weights $n-i,n+i$, all distinct. The uniform error is bounded on the entire unbounded domain.

**Sharp threshold with a large value in every term.** For $n\ge2$ and $0<\varepsilon\le1$, impose the condition that each term attains $1-\varepsilon$ or more at some partition. [PrimeStarMatch](GraphCounts/PrimeStarMatch.lean) proves that fewer than $p(n)$ terms are possible if and only if $(1-\varepsilon)^2\le(n-1)\varepsilon^2$. The star construction now takes arbitrary nonnegative rational parameters. Without the extra condition [PrimeMissingOwner](GraphCounts/PrimeMissingOwner.lean) still gives a necessary condition. At some partition the values of the individual terms have sum of squares at most $(n-1)\varepsilon^2$. Assign each term to a partition maximizing it. At a missed partition select a downward change toward each maximizer. There are at most $n-1$ downward neighbors, and the exchange identity bounds each group of terms.

**Vanishing error.** [PrimeVanishingError](GraphCounts/PrimeVanishingError.lean) proves $p(n)\le s\exp(67\sqrt{n\varepsilon/(1-\varepsilon)})$ for nonnegative products, $n\ge1$ and $0\le\varepsilon\le1/2$. The estimate is uniform and finite. In particular $\log s\ge\log p(n)-o(\sqrt n)$ whenever the error vanishes. The proof normalizes the terms with a common set of reference weights and applies an arithmetic-geometric mean bound to weighted one-coordinate replacements. The summable penalty uses the same telescoping estimate twice, first for multiplicities and then for lengths.

**Averaging projections.** [PrimeResidueScaled](GraphCounts/PrimeResidueScaled.lean) proves a finite size and error guarantee. For each of $m$ distinct primes $q$, delete lengths divisible by $q$ and keep one product for each distinct projection of a partition. Require $i m_i\le n$ and give each accepted projection weight $1/(m+k)$. If the smallest $k+1$ primes have product exceeding $kn$, then any $k+1$ successful tests cover all lengths. Their product divides the weight difference, whose magnitude is at most $kn$. Thus only legal inputs pass more than $k$ tests. The error is at most $k/(m+k)$.

The [independent check](tests/check_projections.py) exhausts 1,318,354 locally bounded inputs of orders 2 through 12. It counts projected assignments by filling the missing weight with parts of size $q$. At $n=200000$, $k=4$ and the eight primes from 11 through 37, the ratio of terms to $p(n)$ is about $0.0000139065$ at error $1/3$. This compares representation sizes only.

**Common shifts.** [PrimeCoinMixture](GraphCounts/PrimeCoinMixture.lean)
proves a finite comparison between the probabilities of weights $n$ and
$n-\Delta$. Select indices independently with probabilities $p_i$.
Given the selected set of size $M$, draw an arbitrary nonnegative integer
offset $c$ independently of $X\sim\mathrm{Bin}(M,1/2)$. For $Y=c+hX$,
$h>0$ dividing $\Delta$, $0<a\le1/4$ and $2\Delta\le am$, the bound is

$$\Pr(Y=n)\le e^{8a\Delta}\Pr(Y=n-\Delta)+e^{-a^2m/8}+2^m e^{-\sum_i p_i/2}.$$

The offset law may depend on the selected set. This is one step in the
asymptotic argument for nonnegative products.

For the lower bound, put the even lengths on one side and the odd lengths on the other. Pair $2t$ with $t$ for odd $t$ of large totient. Select a code by divisor parities and group by original weight. Repeating each chosen length $q$ times costs a factor of $q$ in weight and gives a factor of $q^2$ in separation. Padding with ones now completes a rectangle of legal inputs. [PrimeCPBound](GraphCounts/PrimeCPBound.lean) shows why the loss from grouping is independent of $n/u$.

At $u=n$ the allowed factor is $2^n$. Even then this representation needs $\exp(\Omega(\sqrt n))$ summands. The exact cache has $\exp(o(\sqrt n))$ entries. A binary contraction tree can exploit different factorizations at different cuts.

For all sufficiently large integers $u$ and every $n\ge u$, [PrimeProductScale](GraphCounts/PrimeProductScale.lean) gives an explicit nonnegative rational sum of at most $2^{C\lfloor\sqrt u\rfloor}$ products of single-variable functions. On every partition of $n$ it is within a factor $2^{\lfloor n^2/u\rfloor}$ of the Burnside term. There is no requirement off this slice.

Write $x_d$ for the count of multiples of $d$. Then $\sum_d\varphi(d)x_d=n$ and twice the orbit exponent is $\sum_d\varphi(d)x_d^2$ minus the number of odd cycles. Put $q=\lfloor n/u\rfloor$. Use the tangent at $qz_d$ for each square, with one product for each nonnegative vector $z$ of totient weight at most $n/q$. The choice $z_d=\lfloor x_d/q\rfloor$ loses at most $qn/2$ bits. [PrimeAffineProduct](GraphCounts/PrimeAffineProduct.lean) gives the integer slopes and rational coefficients.

For the number of terms, [PrimePhiAverage](GraphCounts/PrimePhiAverage.lean) bounds the mean of $(d/\varphi(d))^2$ by $\exp(6)$. With partial summation this reduces the logarithm of the generating function to bounding a sum of $\log(1+2(k/d)^2)$. Majorize each summand by twice the difference between $\log(1+4k/d)$ and its shift by $4k$. The remaining sum is bounded by twice the logarithm of a central binomial coefficient. The finite test covers 1,106 partition and step-size pairs through order 10 with integer arithmetic.

### Crossing paths with varying prime factors

[PrimeTraffic](GraphCounts/PrimeTraffic.lean) proves `rank_from_paths`. At a cut $P,J$, take weighted paths from $P$ to $J$ of $L$ steps. Each left-to-right crossing replaces $at$ by $bt$, with both lengths at most $W$ and coprime to six. The multipliers are primes not dividing $t$ and $t$ has at most $q/4$ distinct prime factors. Let $B$ bound the mass at any one length at any one time. For $q\ge2$, $n\ge24$, $8mW\le n$ and a menu containing $1,2,3$, rank is at least $2^m$ if
$$
2q^2m L W B < \text{total path mass}.
$$
The paths and occupation estimate are hypotheses here. This is a separate finite result from the unconditional grid argument.

[PrimeExtract](GraphCounts/PrimeExtract.lean) colors the primes to select a compatible family, retaining at least a $1/(2q^2)$ fraction. In [PrimeCrossRank](GraphCounts/PrimeCrossRank.lean), two lengths among $1,2,3$ are on the same side. They can pad every subset to weight $n$ using a constant number of cycles, so the interaction with padding is a row factor even when the paired multipliers vary.

[PrimePathCount](GraphCounts/PrimePathCount.lean) proves a finite reconstruction bound for paths that transfer one unit at a time between two lists of coordinates. For fixed intermediate and complementary tuples after removing the active positions, the number of preimages is bounded by the two binomial coefficients for choosing the completed positions. The module also bounds their ratio to the two prefix costs. The independent width test enumerates 9,951 paths on five coordinates, including 64,351 time slices, and checks 36 variable-multiplier minors with both orientations of the three padding choices.

### Upper bounds below the partition scale

[PrimeAsymptotic](GraphCounts/PrimeAsymptotic.lean) proves `below_partitions` for the actual cache and number of calls. For every pair of natural numbers $c,k$ and all sufficiently large $n$, simultaneously for all moduli,
$$
\max(M,C)^{c(1+\lambda(n))^k}\le 2^{\lfloor\sqrt n\rfloor},
$$
where $C$ is the number of calls and $\lambda$ is bit length. In particular $\log C=o(\sqrt n/(\log n)^k)$ for every fixed $k$. The proof uses only a dyadic divisor estimate, a squarefree decomposition and elementary integer inequalities.

[PrimeUniform](GraphCounts/PrimeUniform.lean) and [PrimeTuned](GraphCounts/PrimeTuned.lean) sharpen the finite bound. Suppose $n\le2^{2d}$, $q\ge1$, $0\le b\le d$, and $L=q+\lambda(4\lambda(2d)+1)+1$. Then
$$
b+1+q(7+2L2^L)\le\sqrt{qd}\quad\Longrightarrow\quad
\max(M,C)\le 2^{14(2d+3)^3 2^{d-b}}.
$$
[PrimeMoments](GraphCounts/PrimeMoments.lean) marks distinct prime divisors, gaining a factorial by repeated division. [PrimeStrata](GraphCounts/PrimeStrata.lean) groups the remaining indices by the bit length of their largest prime. Both the input-dependent choice in `tuned_bound` and the fallback for small inputs are verified.

The following interpretation uses ordinary asymptotics. With $d=\lceil\lambda(n)/2\rceil$ take $q=\lfloor\lambda(d)/2\rfloor-5\lambda(\lambda(d))$ for large $d$. Then $qL2^L=O(\sqrt d/(\log d)^2)$ and $b\sim\sqrt{d\log_2 d/2}$ is attainable. Consequently
$$
\log\log C\le \tfrac12\log n-(\tfrac12-o(1))\sqrt{\log n\log\log n}.
$$
The unmarked logarithms are natural. These are bounds on recursive calls. Polynomial overhead per call using an ordered dictionary is a separate algorithmic argument. The [GraphCounting project by danil179](https://github.com/danil179/GraphCounting) uses a different grouping by rough parts and gives a formal logarithmic-cost bound.

### Matching the leading correction from below

[PrimeLowerPlan](GraphCounts/PrimeLowerPlan.lean) supplies a finite lower certificate, paired with the upper bound in `two_sided`. Whenever `planLower D = some a` and $2^D\le n$, both counts are at least $2^{2^a}$. The routine may return `none` at small sizes, where the earlier cube bound remains available. To inspect a certificate without enumerating any graphs, run Lean on

```lean
import GraphCounts.PrimeLowerPlan
open GraphCounts.BitLayer.OnePass.Cut
#eval planLower 256   -- some 66
#eval planLower 1024  -- some 338
```

[PrimeBand](GraphCounts/PrimeBand.lean) obtains enough primes in separated intervals from the central binomial coefficient. [PrimeBalance](GraphCounts/PrimeBalance.lean) pairs two label vectors with equal sums and reflects the labels of the second vector. All products have the same bit budget. [PrimeProducts](GraphCounts/PrimeProducts.lean) bounds multiplicities by $(2k)^{2k}$ for $2k$ factors. [PrimePacking](GraphCounts/PrimePacking.lean) checks that all subsets of the chosen products fit in the available weight.

For the asymptotic interpretation on paper, write $D=\lfloor\log_2 n\rfloor$, $d=\lfloor D/2\rfloor$, $s=\lambda(d)$ and $b_*=\sqrt{ds/2}$. The automatic choice has $k\sim\sqrt{d/(2s)}$, $m\sim\sqrt d/s^2$, and $L=s/2+O(\log s)$. The band endpoints have bit length at most $(1+o(1))b_*$. The product ceiling is $d-O(k)$ bits, and the floor is smaller by $2kL\sim b_*$. The loss from multiplicities after the gain from label choices is $O(k\log s+s)=o(b_*)$. Thus both the supply and weight tests allow $a=d-b_*+o(b_*)$ for large $D$. Together with the upper bound this gives
$$
\log\log M,\ \log\log C=\tfrac12\log n-(\tfrac12+o(1))\sqrt{\log n\log\log n}.
$$
The finite implications and the parameter functions are formalized. This last limiting calculation is analytic.

## Sparse binomial sampling

[SparseTotal](GraphCounts/SparseTotal.lean) proves `sparse_reduction` for the full sequence. The selector is `Sparse.select Excess.budget N`. Its position depends on the order alone. The exact number of distinct orders through layer $n$ is
$$
 A(n)=\sum_{d=1}^n\sum_{k=1}^d
 \max\{0,\mathrm{heightAt}(d,k)-\mathrm{firstFree}(d,k)\}.
$$
The lower endpoint `firstFree` is the maximum of `Excess.startAt` and $k+\binom{\max(2k-d,0)}2$. This intersection matters already at $d=10,k=2$. Correct replies at just those orders suffice to recover $a(n)$. Each order is below $64(n+1)^4$. [SparseEndpoints](GraphCounts/SparseEndpoints.lean) generates the offsets, residues and bounds internally. [SparseLayer](GraphCounts/SparseLayer.lean) builds constant-support rectangles, [SparseOrders](GraphCounts/SparseOrders.lean) reserves only the actual positions up to the last read, and [SparsePrefix](GraphCounts/SparsePrefix.lean) proves agreement for all targets sharing an order.

[SparseRecover](GraphCounts/SparseRecover.lean) proves `Sparse.graph_strip`. Suppose that the coefficients of the reduced polynomial of degree $D=2d$ are known modulo $2^{u+z_i}$, where $0\le z_i\le t$. The decoder obtains every coefficient modulo $2^{u+t}$ from a predetermined subset of at most $t(D+1)$ consecutive orders satisfying the isolation bounds. At a selected order $N$ the reply is bit $\binom{N}{2}-Nd+\binom{d+1}{2}+u+j$ of $N!a(N)$. The choice of $j$ depends only on the schedule. Any column can be fixed by setting $z_i=t$.

[SparseCount](GraphCounts/SparseCount.lean) proves that the number of reads is exactly $\sum_i(t-z_i)$. The proof tracks an additive subgroup of differences, halves it on each successful read and uses consecutive Pascal inversion to force termination. [SparseScan](GraphCounts/SparseScan.lean) proves that changing any unrequested replies leaves the output unchanged. These proofs concern a single strip. The multi-strip packing estimates and running time of the sparse algorithm are separate from the single-tape results.

[SparseExecutable](GraphCounts/SparseExecutable.lean) proves `Fast.executable`. Build the plan once with `p := Fast.book Excess.budget n`. The list `Fast.schedule p` gives the order and the zero-based digit of each requested bit of $N!a(N)$. Supply a function `r` from orders to replies to `Fast.run p n r`. Only replies on this list matter. The implementation uses stored vectors and skips empty supports. Its functional correctness is formalized. The sparse implementation has no formal running time bound.

Run `python3 -B tests/check_lean_sparse.py 10` after `lake build` for a direct check of the executable. It compares all 697 order and digit pairs, all 55 coefficients, and the eleven counts starting with the empty graph. The last requested order is 8,178. Answers come from independent isolated polynomial evaluations. The test also checks columns whose degree exceeds the target order.

Run `python3 -B tests/check_sparse.py 30 --random 4 --exhaustive` from this directory. This implementation stops each strip at the last useful row. It checks offset and residue handling, exhausts small transcripts and compares decoded counts with independent Burnside sums. Its oracle evaluates isolated polynomials at the prescribed orders.

The exact schedules also admit a bound on the last order without rounding. Cut at every start and end of a nonempty column interval. On each resulting rectangle of width $w$, the inverse of a block of $w$ consecutive binomial rows loses at most $O(m\log M)$ bits, with $m$ runs of degrees and maximum order $M$. An exponential potential on the depths of the subgroup bounds the slowest direction. For the two-sided windows this gives $A(n)$ reads and last order $A(n)+O(n^{7/2}\log(n+2))$, on paper. Here $A(n)$ is the exact number of free middle bits. These bounds concern query complexity.

[SparseOverhead](GraphCounts/SparseOverhead.lean) proves `schedule_bound` for every positive integer tuning parameter. [SparseEnvelope](GraphCounts/SparseEnvelope.lean) proves the following finite consequence for the actual executable schedule. Put $x=n+1$ and $L=\mathrm{scaleLog}(n)=O(\log(n+2))$. If every layer through $n$ has `movement` at most $Cx^2$, each requested order satisfies
$$
N < 64x^2 + A(n) + 2(C+26)x^3(\lfloor\sqrt n\rfloor+1)L.
$$
Here `movement` charges decreases of lower endpoints and increases of upper endpoints, clipped at the largest upper endpoint. The variation estimate for the particular cycle envelopes remains analytic. Both bounds include the gaps between layers.

* `python3 -B tests/check_sparse.py 30 --random 3 --hybrid --exhaustive` compares the two exact plans on each layer before seeing answers and reuses safety gaps. Through layer 30 it needs 32,330 reads at 42,803 positions, with last order 66,806.
* `python3 -B tests/check_balance.py --trials 1500` checks the inverse bound, the depth increments, the sorted inequalities and the potential recurrence on 19,540 blocks. The smallest cases also use direct enumeration of the difference group.

## A single subtotal for both tails

[ExcessBulk](GraphCounts/ExcessBulk.lean) sums **all** types of excess $W=\sum_i(i-4)_+m_i\le B$. This subtotal contains the high terms and agrees with the low prediction modulo its precision. If $d-k\le B+2$, every type qualifies, since $W>0$ implies $d-k\ge W+2$. [BulkWindow](GraphCounts/BulkWindow.lean) supplies a sound sparse frame. [BulkDecoder](GraphCounts/BulkDecoder.lean) proves the triangular reduction with a supplied table (`bulkRead_ok`) or internal enumeration (`bulkRun_ok`). It also proves `no_queries` for budgets covering all columns.

* `python3 -B tests/check_bulk.py 30 --lean` compares a dynamic program in prime-factor order with direct enumeration and the Lean implementation. The default squared bit-length budget closes 462 of 465 columns, leaving 383 reads compared with 32,330 before this shortcut. All 406 columns through layer 28 close.
* `python3 -B tests/check_bulk.py 12 --budget 2 --lean` exercises a smaller budget and needs 1,103 reads spread across 28 columns. Unused answers are set to one.

[BulkExecutable](GraphCounts/BulkExecutable.lean) proves `BulkDP.run_ok` for the cached algorithm. [BulkCorrespondence](GraphCounts/BulkCorrespondence.lean) identifies the subtotal with the cycle sum. [BulkRecurrence](GraphCounts/BulkRecurrence.lean) verifies merging, and [BulkCached](GraphCounts/BulkCached.lean) verifies the table computation under any permutation of the allowed lengths. The Lean code counts remaining labels and uses the full orbit exponent before dividing by the common power of two. The independent Python check counts accumulated labels and uses the reduced exponent throughout.

These are query counts with preprocessing. Internal enumeration runs in polynomial time for budgets $O(\log^2 d)$. The independent dynamic program can accommodate larger budgets by processing lengths at least five on at most $5B$ points before adding the three small lengths. No time bound for that implementation is formalized here.

## Computing both ends before querying

[TwoSided](GraphCounts/TwoSided.lean) proves `Excess.both_ok`. It generates the restricted cycle lists, sums the terms at both ends and uses ordinary triangular samples only for the middle interval. [ExcessFloor](GraphCounts/ExcessFloor.lean) supplies the lower estimate. With $r=d-k$, $5r\le k$, and $W$ as below,

$$
 e\ge \binom{k-r+1}{2}+r^2+(k-3r)W.
$$

Consequently the same lists giving the high contribution also determine many low bits by summation modulo a power of two. If the two predicted ranges overlap, no bit is queried in that column. All bounds, multiplicities and corrections for carries are computed inside the Lean decoder. Only the prescribed graph bits are assumed correct.

| Target order | Original triangular | Extremal windows | High terms known | Both ends known |
| ---: | ---: | ---: | ---: | ---: |
| 12 | 4,648 | 2,510 | 1,813 | 1,335 |
| 20 | 25,953 | 14,986 | 10,283 | 7,805 |
| 24 | 47,754 | 28,376 | 19,166 | 14,727 |
| 100 | 7,018,849 | 4,586,763 | 3,497,847 | 2,925,549 |
| 200 | 88,387,135 | 59,109,702 | 51,220,397 | 44,325,121 |

Run `python3 tests/check_extremal.py --both --decode 24 --verify 44` after building. The program checks all 300 endpoint and offset tuples, including four columns with a carry at the upper cutoff, and compares the decoded counts with independent Burnside averages. At orders 100 and 200 only the schedule lengths are computed. The predictions save $\frac7{144}n^3(\log_2 n)^2+O(n^3\log n)$ observations relative to the extremal windows with the stated budget. The asymptotic estimate and time bound are outside Lean. The additional computation increases preprocessing costs.

## Removing known high terms

[OffsetAlgorithm](GraphCounts/OffsetAlgorithm.lean) improves the number of observations by computing selected contributions before decoding. For a list of $k$ nontrivial cycle lengths $l_i$ with $d=\sum(l_i-1)$ put $r=d-k$, $W=\sum_i\max(0,l_i-4)$ and $P=\max(r,6r-4k-2)$. [ExcessLoss](GraphCounts/ExcessLoss.lean) proves the stability bound

$$
4e+PW\le 2k(k+1)+Pr,
$$

where $e$ is the reduced exponent. A prescribed threshold therefore forces every term above it to have $W\le B$. [HighTerms](GraphCounts/HighTerms.lean) computes their exact sum $K$ by sorting cycle types and applying the centralizer formula. Once the unknown remainder is smaller than $2^h$, the residue of the whole coefficient modulo $2^h$ determines it by subtracting $K$ modulo $2^h$. This accounts for carries without asking for another bit. The optional digit rule in `MaskedDecode` now takes the already known low residue as input.

`Excess.recovery` proves the executable decoder correct for every budget. `Excess.fewer` proves inclusion in the previous query set. With $B=(1+\lfloor\log_2 d\rfloor)^2$, the positive excesses form a partition of an integer at most $B$, with polynomially many choices for the counts of lengths two, three and four. The enumeration runs in polynomial time by the elementary partition bound. The runtime and the asymptotic saving of $\frac5{432}n^3(\log_2 n)^2+O(n^3\log n)$ are analytic claims outside Lean.

Run `python3 tests/check_extremal.py --offset --decode 24 --verify 44` to compare every offset and endpoint with unrestricted enumeration. The decoder recovers orders 0 through 24 from 19,166 bits. Four columns in this test carry across the cutoff. The original independent-column lower bound permits arbitrary table entries, whereas this decoder exploits a known part of each actual graph coefficient.

## Extremal coefficient windows

[ExtremalAlgorithm](GraphCounts/ExtremalAlgorithm.lean) gives a smaller set of queries for the same bit selector as [TriangleGraph](GraphCounts/TriangleGraph.lean). Its executable decoder skips digits supplied in advance. The proof allows gaps anywhere in a column and requires no monotonicity of the endpoints.

For cycle lengths $a_i+1$ let $n_j$ count the indices with $a_i=j$. Put $d=\sum a_i$ and $k=\sum n_j$. Twice the exponent of one summand in the reduced coefficient is

$$
\sum_{u,v}(\gcd(u+1,v+1)-1)n_u n_v + \sum_{j\text{ odd}}n_j .
$$

* [PrimeDual](GraphCounts/PrimeDual.lean) certifies trailing zeros by projecting lengths to prime divisors and testing a scaled sum of squares using integers.
* [PairCeiling](GraphCounts/PairCeiling.lean) proves that one or two lengths suffice to bound the exponent over all lists. The proof uses a Gram representation and a single moment constraint. The certificate includes the linear parity correction.
* [FamilyRecurrence](GraphCounts/FamilyRecurrence.lean) marks one vertex, removes its cycle and derives the two-term recurrence for fixed-point-free permutations with a given number of cycles. [DerangementRows](GraphCounts/DerangementRows.lean) evaluates it with two arrays.
* `Extremal.exact_recovery` computes both endpoints internally. It tries every prime prefix and maximizes the resulting certified lower bounds. It only needs the true bits at selected orders. [ExtremalTickets](GraphCounts/ExtremalTickets.lean) proves their exact cardinality and [ExtremalOptimal](GraphCounts/ExtremalOptimal.lean) gives the matching lower bound for independent columns in these windows. This says nothing about a lower bound for direct computation of the graph count. The analytic formulas for the envelopes, their asymptotics and the runtime of this variant remain outside the formalization.

Run `python3 tests/check_extremal.py --verify 44 --decode 24` after building. The script checks all 451,500 nonempty integer partitions through deficit 44, compares the Lean endpoints against rational calculations for all 300 columns, supplies isolated polynomial samples to the Lean decoder, and compares every result through order 24 with direct Burnside enumeration. Unused sample positions are set to one. The interval calculation for the leading constant uses rational arithmetic.

The smaller schedule uses the original separated triangular orders. The consecutive layout below was proved for the original windows.

## Packing the remaining gaps

[DenseRecovery](GraphCounts/DenseRecovery.lean) proves `Compact.Dense.optimum` and `last_used`. There is a single selector on graph orders. With $T(n)$ as defined below, exactly $T(n)$ bits suffice to recover $a(n)$, and the largest queried order is $T(n)+O(1)$. For a fixed cutoff $D\ge 2^{24}$, write $B$ for `Compact.base D` and $C=B-T(D-1)$. For every $n\ge D$ the largest order is exactly $T(n)+C-1$. Every order from $B$ through that last order occurs exactly once.

[DenseSelector](GraphCounts/DenseSelector.lean) proves that the observation map from independent admissible tables to binary words is bijective. Its inverse recovers every admissible table, including the actual graph coefficients. The finite model has no redundant answer bits. The graph coefficients themselves need not vary independently.

The Lean existence proof chooses a tiling for each large layer and uses the inverse of the observation bijection. It does not verify a running time for this choice. The test below implements a deterministic placement with the same eventual density guarantee and may start using it earlier. The verified executable compact decoder and the single-tape triangular reduction are described separately below.

* [PairedEnds](GraphCounts/PairedEnds.lean) pairs opening row $j$ with closing row $p-1-j$. At each support exactly one of their digits still needs a query. Each paired row therefore occupies a full interval of consecutive orders starting at a specified residue modulo $L$.
* [WidthSupply](GraphCounts/WidthSupply.lean) proves that for $d\ge64$ every width $1\le w\le d/10$ has at least $\lfloor d/2\rfloor-p$ freely placeable interior rows. Take the last closing height with at least $w$ live columns. At the next closing height there must be exactly $w-1$. No column opened in between, so that full strip has width $w$.
* [GapPacking](GraphCounts/GapPacking.lean) shows how to place all the constrained rows for $d\ge 2^{24}$. The cursor advances only by the widths of actual rows. To reach a prescribed residue, split one shift plus a period into 100 almost equal integers, then split each integer into two widths with enough rows remaining. The bound on consumption applies simultaneously to the entire list. Append unused interior rows at the end.

[check_gapfree.py](tests/check_gapfree.py) constructs the full schedule and decodes it independently. Run `python3 tests/check_gapfree.py 24 --random 4` to compare with direct Burnside counts and arbitrary allowed tables. At 20 the 25,953 probes reach order 66,416, compared with 256,552 in the compact Lean implementation. The command `python3 tests/check_gapfree.py 512 --schedule-only` checks row placement without computing graph counts. It finds no gaps from layer 271 through 512. This finite check does not establish the onset of gap-free behavior for all larger layers.

## Nearly consecutive orders at the information bound

[CompactDecode](GraphCounts/CompactDecode.lean) proves `Compact.compact_recovery` for the same $T(n)$ bits of information, in the same ticket order as the triangular construction. It uses a different graph order and bit position for each ticket. With $m=n+1$, [CompactOptimal](GraphCounts/CompactOptimal.lean) proves injectivity of the observation map, uniqueness of the orders and the bound

$$
 N < T(n) + 64(m+1)^2 + 16(\lambda(2m)+1)m^3 .
$$

The leading coefficient for the largest order now matches that for the number of replies. The lower bound concerns full recovery in the independent-column model. [CompactGraph](GraphCounts/CompactGraph.lean) proves that the selector depends only on the order and gives exactly the required observations of the graph coefficients. The compact result includes a verified executable decoder. The separate single-tape cost and completeness proofs below concern the triangular schedule.

**How the construction works.** Cut the height axis at all the $Z_k$ and $H_k$. Between two successive endpoints $u,v$ the live supports form an interval $a,\ldots,a+w-1$. Write $p=\lambda(2d)-1$ and $s_i=v_2\binom{i}{a}$ for support $i$. Scale every coefficient by $2^p$. The desired scaled digits in this rectangle have heights $u+p,\ldots,v+p-1$. Read the digits of column $i$ at heights $z+s_i$. The identity

$$
 \binom Ni\binom ia=\binom Na\binom{N-a}{i-a}
$$

turns the next unknown bits into a Pascal system modulo two. The receiver corrects the predicted carry at height $z+v_2\binom Na$. For $u+p\le z<v$, all $w$ digits are new and any $w$ consecutive orders suffice. The opening rounds skip digits already known from the preceding rectangle. The closing rounds return to ordinary bit heights and use just the complementary digits. Short rectangles use only ordinary triangular rows. [CompactBlock](GraphCounts/CompactBlock.lean) proves uniqueness and [CompactSweep](GraphCounts/CompactSweep.lean) implements the transition between rectangles.

Run `python3 tests/check_decoder.py --compact 12` after building. The test independently constructs and checks the physical addresses, evaluates the isolated layers there and sends only the dense replies to Lean. The target counts use the unrestricted Burnside sum. Through order 12 the 4,648 queries have largest order 53,240.

## Exactly one query per free coefficient bit

[TriangleCompleteness](GraphCounts/TriangleCompleteness.lean) proves `Triangle.graph_table`, `Triangle.counting_table` and `Triangle.complete`. The machine lists distinct graph orders in a prescribed order and receives one bit of $N!a(N)$ per listed order. It makes no queries in the gaps. The selected bit depends only on $N$. The oracle language is complete for the formal unary MP class under these truth-table reductions.

For $1\le d\le n$, divide the normalized layer $P_d$ by $2^{\binom{d+1}{2}}$. Let $c_k$ be its coefficient at support $d+k$, for $1\le k\le d$. Write $\lambda(d)$ for binary length and $r=d\bmod k$. The following two constraints define the **independent-column model**.

$$
 2^{Z_k}\mid c_k,\quad 0\le c_k<2^{H_k},\qquad Z_k=k+\binom{\max(2k-d,0)}2,
$$

$$
 H_k=1+(d+k)\lambda(d)+\left\lfloor\frac{k(d+1)-r(k-r)}2\right\rfloor .
$$

**Why the remainder matters.** Let $s=d+k=kq+r$. For each cycle length $x$, the sum of its gcds against the list of cycle lengths is at most $\min(kx,s)\le rx+(k-r)q$. Use $kx$ when $x\le q$ and $s$ when $x\ge q+1$. Summing over all cycles bounds twice the internal orbit count by $ks-r(k-r)$. [RemainderLoss](GraphCounts/RemainderLoss.lean) proves this correction and the new height bound.

[WindowInformation](GraphCounts/WindowInformation.lean) proves that the graph coefficients meet both constraints. If the columns may vary independently, the number of possible tables is $2^{T(n)}$, where

$$
 T(n)=\sum_{d=1}^n\sum_{k=1}^d(H_k-Z_k).
$$

[FirstBand](GraphCounts/FirstBand.lean) proves $192T(n)\le 7m^4+326(\lambda(2m)+1)m^3$ with $m=n+1$, using just the savings at $k>d/2$. For comparison, the following analytic estimate is separate from the formal proof. On $1/(j+1)\le x\le 1/j$ put $f(x)=(1-jx)((j+1)x-1)$ and set $f(0)=0$. The pieces agree at the endpoints and have slopes of absolute value at most one. Thus $\sum_{k=1}^d r(k-r)=d^2\sum_k f(k/d)=d^3\int_0^1 f+O(d^2)$. Integrating each piece gives $1/(6j^2(j+1)^2)$, so the integral is $(\pi^2/3-3)/6$. Summing the remaining terms gives $T(n)=(5-\pi^2/3)n^4/48+O(n^3\log(n+2))$.

Consequently any exact protocol that recovers every allowed table must use at least $T(n)$ binary replies in the worst case. [TriangleOptimal](GraphCounts/TriangleOptimal.lean) proves injectivity of the observation map at equality. The lower bound applies to full reconstruction in this enlarged model. It does not prove a query or running-time lower bound for computing $a(n)$ alone.

**The triangular construction.** Take the least power of two $L>2d$. To recover digit $h$ of $c_k$, choose a fresh order $N\equiv d+k\pmod L$. By [PascalParity](GraphCounts/PascalParity.lean), $\binom N{d+k}$ is odd and $\binom N{d+j}$ is even for $k<j\le d$. At plane $h$, process the columns in increasing order. Subtracting the contribution of all known digits leaves only $2^h$ times the desired digit modulo $2^{h+1}$. The bit at position $\binom N2-Nd+\binom{d+1}2+h$ of the scaled count, XOR the predicted bit, gives this digit. The [decoding proof](GraphCounts/TriangleDecode.lean) covers arbitrary allowed columns.

[TriangleRanks](GraphCounts/TriangleRanks.lean) proves that ordinals $0,\ldots,T(n)-1$ enumerate the probes without repetitions. [TrianglePacking](GraphCounts/TrianglePacking.lean) decodes this dense word. [TriangleBudget](GraphCounts/TriangleBudget.lean) bounds the query count. Compared with the consecutive schedule below, the triangular schedule uses fewer answers at the expense of larger orders. At $n=12$ it uses 4,648 bits and at $n=20$ it uses 25,953. Each order is less than $64(n+2)^2+3(n+1)^4$.

After building, run `python3 tests/check_decoder.py --packed 20` for the dense decoder or `python3 tests/check_decoder.py --triangle 12` for the version indexed by physical order. Both tests generate the observed bits from the isolated layer formula and compare with independent Burnside sums at the target orders.

## Retiring coefficients at their individual precision bounds

The [shrinking schedule](GraphCounts/TaperCompleteness.lean) gives a uniform polynomial-time reduction from $a(n)$ to one prescribed bit of $N!a(N)$ at each order $N$. The position depends only on $N$. Its bit language is complete for the formal unary MP class under single-tape truth-table reductions. These are scaled counts. A bit of the unscaled integer $a(N)$ would be a different oracle.

Let $m=n+1$ and write $\lambda(x)$ for the binary length of $x$. The number $S_m$ of required samples satisfies

$$
\left|24 S_m - m^4\right| \le 40(\lambda(2m)+1)m^3.
$$

[The finite bounds](GraphCounts/SwapBudget.lean) also account for $64(m+1)^2$ unused positions in the reply prefix. The five schedules below all recover $a(12)=165091172592$. The leading coefficient measures the sample count as $n$ grows. It does not describe the running time.

| Decoder | Leading sample term | Required samples at order 12 |
| --- | --- | ---: |
| [Full degree](GraphCounts/QuarticDecode.lean) | $2n^4$ | 51,440 |
| [Significant bits](GraphCounts/ShortDecode.lean) | $n^4/4$ | 21,705 |
| [Known roots](GraphCounts/FactoredDecode.lean) | $n^4/8$ | 10,924 |
| [Retire finished columns](https://github.com/FromOceans/counting-unlabeled-graphs/blob/e678efe551fe744b8ea078ed1acacabaa337d23c/lean/GraphCounts/TaperDecode.lean) | $n^4/16$ | 8,226 |
| [Trim both ends](GraphCounts/TaperDecode.lean) | $n^4/24$ | 8,149 |

**Why the degree can shrink.** Let $P_d$ be the normalized deficit-$d$ layer in the binomial basis. Set $s=\binom{d+1}{2}$, $p=\lambda(2d)-1$ and $c_i=2^p [\binom{X}{i}](P_d/2^s)$, where brackets extract a binomial-basis coefficient. Only $d+1\le i\le 2d$ can occur for $d>0$. At support $i=d+k$, [TaperBounds](GraphCounts/TaperBounds.lean) proves

$$
 c_{d+k}<2^{p+A+Bk},\qquad
 A=d\lambda(d)+d+1,\qquad B=\lfloor(d+4)/2\rfloor+\lambda(d).
$$

Indeed the orbit bound $2E+id\le i^2+2i$ gives $E+id-\binom i2-s\le d+k\lfloor(d+4)/2\rfloor$. Pairing the factors of $i!$ in opposite orders gives $i!\le (d+1)^i\le 2^{i\lambda(d)}$. Combining the bounds yields the stated precision. After the first $k$ coefficients are exact, they can be subtracted before interpolating the rest.

**One pass.** At the first active support $l$, the stored residue for column $i\ge l$ has $h+v_2\binom il$ bits. Earlier columns are exact. Let $F(N)=\sum_i\binom Ni c_i$, and let $L(N)$ use the stored values. Write $u_i$ for the next unknown bit of column $i$. With $q=h+v_2\binom Nl$, [TaperParity](GraphCounts/TaperParity.lean) and [TaperRow](GraphCounts/TaperRow.lean) give

$$
 F(N)-L(N)\equiv 2^q\sum_{i=l}^{2d}\binom{N-l}{i-l}u_i
 \pmod{2^{q+1}}.
$$

To see this, expand the omitted part of each column and use $\binom Ni\binom il=\binom Nl\binom{N-l}{i-l}$. After removing powers of two, both odd factors are one modulo two. The congruence makes all bits below $q$ identical. The XOR of bit $q$ of the two evaluations supplies the right-hand parity. [TaperBit](GraphCounts/TaperBit.lean) reads the bit of $F(N)$ at position $\binom N2-Nd+s-p+q$ of the scaled count. Consecutive orders give an invertible binomial system modulo two by finite differences. This recovers all $2d-l+1$ new bits.

**Changing the first active column.** Initially $h=0$, and all requested residues are zero because $v_2\binom il\le p$. At $l=d+k$ stop when $h=p+A+Bk$. Column $l$ is then exact. Reset $h$ to $A+Bk$ and advance $l$ by one. The new precisions fit inside the residues already stored. This is the invariant proved by `Taper.transfer`. The first stage costs $A+B+p$ passes and every subsequent stage costs $B+p$. If only completed columns are removed, the exact sample count in this layer is

$$
 Ad+(B+p)\binom{d+1}{2}.
$$

**Skipping columns with known low bits.** A permutation moving $d+k$ points in $k$ nontrivial cycles has at least $r=\max(2k-d,0)$ transpositions. Each cycle contributes at least one internal edge orbit, and each pair of cycles contributes at least one orbit between them. Two transpositions contribute a second such orbit. Since $\binom{d+k}{2}+s=(d+k)d+\binom{k}{2}$, [SwapFloor](GraphCounts/SwapFloor.lean) gives

$
2^{p+Z_k}\mid c_{d+k},\qquad Z_k=k+\binom r2 .
$

At stage $k$, omit every column $d+j$ with $j\ge k$ and $Z_j\ge p+A+Bk$. Their next bits vanish throughout this stage, including the column-dependent valuation shifts. Since $Z_j$ is nondecreasing, [the remaining columns](GraphCounts/SwapWindow.lean) are consecutive. Each pass uses exactly their number of evaluations. The width can grow when new columns become active.

[SwapSavings](GraphCounts/SwapSavings.lean) sums the omitted passes by column. Their total in layer $d$ differs from $\sum_{k=1}^d Z_k$ by $O(d^2\log(d+1))$. This sum lies between $d^3/12$ and $(d^3+8d^2+5d)/12$. The leading cost per layer therefore falls from $d^3/4$ to $d^3/6$, giving $n^4/24$ after summation.

[TaperSchedule](GraphCounts/TaperSchedule.lean) verifies disjointness of the intervals. [TaperLoops](GraphCounts/TaperLoops.lean) implements both loops with bounded storage. Run `python3 tests/check_decoder.py --taper 12` after building to compare all decoded counts through order 12 with direct Burnside sums. The test evaluates only the required isolated layers at the large orders and fills every unused position with one.

## Factoring out the known roots

[FactoredCompleteness](GraphCounts/FactoredCompleteness.lean) gives a single-tape truth-table reduction from graph counting to one prescribed bit of $N!a(N)$ per order $N$. The choice of bit depends only on $N$. The resulting language is complete for the formal unary MP class under these reductions. The claim concerns the scaled integer. It does not give a one-bit reduction for the unscaled $a(N)$.

Write $m=n+1$ and let $S_m$ be the number of sampled orders needed for $a(n)$. [FactoredBudget](GraphCounts/FactoredBudget.lean) proves

$$
m^4-m \le 8S_m \le m^4+(5+6\,\mathrm{size}(2m))m^3.
$$

The full reply prefix has $S_m+64(m+1)^2$ bits, including gaps. At $n=12$ the decoder uses 10,924 samples in 23,468 positions. The leading sample count is $n^4/8$, a factor of sixteen below the first schedule. This comparison measures queries. It makes no claim of a sixteenfold speedup in running time.

The key observation is that a nonidentity permutation of deficit $d$ moves between $d+1$ and $2d$ points. The reduced polynomial from the next section has the form

$$
R_d(N)=\sum_{i=0}^{d-1} b_i\binom{N}{d+1+i}.
$$

[LayerQuotient](GraphCounts/LayerQuotient.lean) constructs a polynomial $Q$ of degree at most $d-1$ with

$$
\binom{N}{d+1} Q(N-d-1) \equiv 2^d R_d(N) \pmod {2^P}.
$$

Here $P$ covers the desired precision and the valuation of the multiplier at every sample. In the binomial basis, the coefficient $q_i$ solves $\binom{d+1+i}{d+1}q_i\equiv 2^d b_i$ at this precision. The power of two in the binomial factor divides $2^d$, and its odd part is invertible. This explains both the scaling and the extra $d$ rounds used to project back to $b_i$.

In round $h$, write $B=\binom{N}{d+1}$ and $s=v_2(B)$. For $v=Q(N-d-1)$, the low $h$ bits of $v$ are already known. Bit $s+h$ of $Bv$ differs from bit $s+h$ of $B(v\bmod 2^h)$ by bit $h$ of $v$ modulo two, since $B/2^s$ is odd. [FactoredBit](GraphCounts/FactoredBit.lean) locates the first bit in the scaled graph count. The second is computable from the previous row. Thus $d$ consecutive orders give enough corrected evaluations for the next row. [FactoredLift](GraphCounts/FactoredLift.lean) and [FactoredMachine](GraphCounts/FactoredMachine.lean) verify the cost of the resulting procedure.

Run `python3 tests/check_decoder.py --factored 12` from this directory after building. The test generates isolated layer bits from partitions, sets every gap to one and compares [the executable Lean decoder](GraphCounts/FactoredDecode.lean) against direct Burnside sums for all orders through 12.

## A shorter schedule for the scaled counts

[ShortDecode](GraphCounts/ShortDecode.lean) proves `BitLayer.Short.short_recovery` for a second executable decoder. It reads one prescribed bit of $N!a(N)$ per sampled order. For $m=n+1$ its Boolean input has length at most

$$
64(m+1)^2 + \frac{m^4+(4+6\,\mathrm{size}(2m))m^3}{4},
$$

where size is binary length. [ShortBudget](GraphCounts/ShortBudget.lean) proves the finite bounds. The leading term in the number of samples falls from $2n^4$ to $n^4/4$. For $n=12$ the two schedules use 51,440 and 21,705 positions respectively, excluding gaps. This is a bound on queries. [ShortCompleteness](GraphCounts/ShortCompleteness.lean) proves `Short.graph_table`, `Short.counting_table` and `Short.complete` for the shorter schedule on a single tape. The machine lists the prefix through the last block, including gaps. The reply-length bound above includes those gaps.

[ModularBacksolve](GraphCounts/ModularBacksolve.lean) takes finite differences modulo $2^h$ at the new origin. In descending degree order, each difference gives the desired binomial coefficient after subtracting the known contributions of higher degrees. [LiftMachine](GraphCounts/LiftMachine.lean) stores one row of residues, evaluates it at the next block and appends the observed bit to each evaluation. This works even if the final evaluations exceed the modulus. Only the quotient coefficients must fit. The machine needs no exceptional layers tabulated in advance.

For deficit $d$, [LayerValuation](GraphCounts/LayerValuation.lean) bounds each normalized orbit exponent between $d(d+1)/2$ and $d^2+2d$. For a group element moving $u$ vertices, first bound its fixed edges between the number of pairs of fixed vertices and that number plus $u$. Average over the cyclic group, using the mean $d$ of $u$, the inequality $(u-d)^2\ge0$ and the support bound $u\le 2d$. Thus every coefficient has a known zero suffix. [ShortLayer](GraphCounts/ShortLayer.lean) divides it out before interpolation and [ShortSchedule](GraphCounts/ShortSchedule.lean) assigns disjoint blocks to the remaining bits.

## One prescribed bit per scaled order

[QuarticDecode](GraphCounts/QuarticDecode.lean) proves `BitLayer.quartic_recovery`. To recover $a(n)$ it suffices to read one prescribed bit of $N!a(N)$ at each required order $N<64(n+2)^2+2(n+1)^4$. [OrderBit](GraphCounts/OrderBit.lean) computes the position from $N$ alone. All unused bits in the Boolean input vector are arbitrary.

At deficit $d>0$ the block begins at $64(d+1)^2+2d^4$. Each of $4d^2+1$ rounds uses $2d+1$ fresh consecutive orders. Evaluate the previous coefficient residues at those orders, append the new bit to each evaluation, and interpolate modulo the next power of two. The proof uses natural-number arithmetic and no field inversion. The decoder is executable. [BitTruthTable](GraphCounts/BitTruthTable.lean) proves the single-tape time bound with a second decoder. It uses the same bit positions. The $(2d+1)$-st difference vanishes, so the previous $2d+1$ residues predict the low bits at the next order. For $d \ge 64$ the last block gives the full evaluations. The machine may hardwire the finitely many small coefficient tables. The executable decoder above avoids these tables.

[ProbeMachine](GraphCounts/ProbeMachine.lean) proves `probe_iff_graph` and computes the position in polynomial time. The theorem `unary_bit_table` reduces every unary counting function to this one Boolean sequence. [UnaryBitComplete](GraphCounts/UnaryBitComplete.lean) proves `probe_complete` for the class `UnaryMP` defined there. A language in that class tests a polynomial-time specified bit of a unary witness count. The oracle bit is taken **after multiplying by the factorial**. No assertion about a single raw bit of $a(N)$ follows.

## Direct conditional reduction

[EnumerationReduction](GraphCounts/EnumerationReduction.lean) proves `UnaryVerifier.enumeration_reduce` and `enumeration_hardness`. Given an `Enumeration` for a verifier, polynomial-time exact graph counting on one tape implies polynomial-time computation of its witness count on one tape. In particular, one such verifier with a hard witness count would rule out polynomial-time graph counting.

The direct proof bypasses this interface by summing over all symmetric targets and assigning zero to rejected targets. The packed-program compiler discussed below is an independent approach.

## Direct single-tape reduction for cycle counts

[LayerMachine](GraphCounts/LayerMachine.lean) proves `cycles_tape`. If exact unlabeled graph counts are polynomial-time computable on a single tape, then so is the sum of $2^{E(\pi)}$ over permutations of $n$ with exactly $c$ cycles, for polynomial parameters $n,c$ of the unary input. The proof includes the zero-defect case and returns zero when $c>n$. The stronger family statement `A_large` applies inside indexed loops. It uses [LayerSamples](GraphCounts/LayerSamples.lean) and uniform interpolation directly and has no program-generation hypothesis.

[JointMachine](GraphCounts/JointMachine.lean) proves `solve_large` by induction on the number of marked lengths. The depth is fixed, but the lengths and requested statistics can vary with the input. [HistogramMachine](GraphCounts/HistogramMachine.lean) proves `cell_large` for an individual valid cell. It recovers the **cardinality** of the permutations satisfying the multiplicity, gcd-sum, cycle and edge-orbit constraints. The construction includes the odd dilation, division by factorials and digit extraction.

[GuardMachine](GraphCounts/GuardMachine.lean) extends the result to arbitrary coordinates with $c\le n$ and positive candidate lengths including 1 and 2. The theorem `cell_total` accepts repetitions among the marks. [DedupMachine](GraphCounts/DedupMachine.lean) tests equality at run time, so the number of distinct marks may vary. Invalid cells are proved empty before being assigned zero.

## Prime labels and histogram columns

[BoundedTests](GraphCounts/BoundedTests.lean) and [FirstMachine](GraphCounts/FirstMachine.lean) implement trial division and bounded selection. [UniformPlan](GraphCounts/UniformPlan.lean) constructs all prime tags, the merged size and normalization for fixed group count. [TargetMachine](GraphCounts/TargetMachine.lean) checks the selection predicate, including mixed-radix matrix recovery.

[ColumnMachine](GraphCounts/ColumnMachine.lean) proves `column_large` under the graph counting hypothesis for uniformly supplied group sizes, target data and coordinate lookups. For a fixed histogram index, $F(1)$ counts the cycles. Only the term $c=F(1)$ can contribute, and the whole column vanishes if that index exceeds the merged size. [MergedColumns](GraphCounts/MergedColumns.lean) proves `merged_columns`, an exact identity replacing the original sum over cycle counts and histogram indices by one column per histogram index. This removes a factor of $N+1$ in the number of candidate pairs scanned for merged size $N$. It does not assert the same improvement in total running time.

[OrbitSweep](GraphCounts/OrbitSweep.lean) sums the remaining orbit coordinate for a fixed table of multiplicities and gcd sums. [CoordinateScan](GraphCounts/CoordinateScan.lean) proves `Scan.families`. Given a uniform enumeration of those tables, the entire tuple-family computation, including both normalizations, is polynomial time under the graph counting hypothesis. The enumeration premise requires a bijection and polynomial-time coordinate access, even inside parameter loops. The newer direct proof uses `Cube.enumerate` instead of this interface.

## Uniform interpolation

[UniformNewton](GraphCounts/UniformNewton.lean) proves that a single tape can generate the complete serialized Newton program, including a variable output index. [NewtonTrace](GraphCounts/NewtonTrace.lean) identifies two triangular instruction streams with the existing recursive compiler. [NewtonMachine](GraphCounts/NewtonMachine.lean) combines generation, sample serialization and evaluation. In a parameter family, a unary degree and origin and a uniformly computable row of binary samples suffice to compute a selected coefficient. This also covers degree zero.

[FamilyConcat](GraphCounts/FamilyConcat.lean) implements polynomially bounded dependent concatenation. [FamilyFold](GraphCounts/FamilyFold.lean) and [FamilyArithmetic](GraphCounts/FamilyArithmetic.lean) implement binary arithmetic folds, factorials and powers with unary exponents.

## Alternative packed-program route

[TapeHardness](GraphCounts/TapeHardness.lean) states the conditional reduction using the same single-tape model for the generator, individual graph count and final output. The precise missing premise is `D.Generable`, polynomial-time generation of `(D.program n).pack` from unary n for the decoder produced by the reduction. A polynomial bound on the length alone would leave this premise open.

[TapeStackEquiv](GraphCounts/TapeStackEquiv.lean) proves `tape_iff_stack` for arbitrary unary-to-binary functions. The reverse simulation stores the scanned symbol in finite control, uses parallel tracks for the two sides of the head, and reverses the collected output once. It respects the left boundary and early halting.

## Conditional stack reduction

[StackHardness](GraphCounts/StackHardness.lean) proves `stack_counting`, `stack_language` and `stack_hardness`. Each unary counting problem has a specific finite decoder. If its packed program can be generated in polynomial time on finite stacks, and an individual graph count can be computed in that model, the witness count is computable in polynomial time on a single tape. The uniformity premise `D.Uniform` remains open.

[PrefixLoop](GraphCounts/PrefixLoop.lean) calls the individual routine in descending order, clearing its workspace each time. [PolynomialCounter](GraphCounts/PolynomialCounter.lean) supplies the query count in unary. [PostprocessCompose](GraphCounts/PostprocessCompose.lean) connects the two resulting strings to the interpreter. These theorems use actual machine executions throughout the prefix and postprocessing stages.

## Single-tape postprocessing

[TapePostprocess](GraphCounts/TapePostprocess.lean) proves `tape_postprocessing`. For every unary counting function there is a finite decoder and a polynomial bounding both input lengths and the number of single-tape steps. The same fixed machine takes the packed program and the serialized graph-count prefix on parallel tracks, returns the canonical witness count, halts and brings the head back to zero. The theorem assumes the two strings are already on the tape. The preceding conditional result supplies the prefix given an individual graph-count routine.

[InterpreterLoop](GraphCounts/InterpreterLoop.lean) proves correctness for every well-formed program and initial store. The interpreter has eleven Boolean stacks. It decodes operation tags, follows unary offsets, restores the traversed store, executes each gate and writes its result. [InterpreterTime](GraphCounts/InterpreterTime.lean) bounds actual dispatches by twelve times the square of the serial work counter. [InterpreterTape](GraphCounts/InterpreterTape.lean) gives the single-tape simulation.

## Machine implementations

[StackArithmetic](GraphCounts/StackArithmetic.lean) implements the five arithmetic gates on nine Boolean stacks. For arbitrary bit strings of lengths $a,b$, each gate takes at most $12(1+a+b)^2$ dispatches, including normalization and cleanup. For canonical inputs this is at most twelve times the arithmetic event charge. [TapeArithmetic](GraphCounts/TapeArithmetic.lean) proves correctness on parallel input tracks of a single tape with a bound of $195(1+a+b)^4$ steps. [GateChecks](GraphCounts/GateChecks.lean) runs the dispatcher on examples including underflow and noncanonical zero.

[WhileTape](GraphCounts/WhileTape.lean) compiles structured finite-stack programs on unary input to a single tape. [WhileWiring](GraphCounts/WhileWiring.lean) allows a program to be inlined into a larger stack bank while preserving its dispatch count and every unrelated stack. The gate bounds alone do not cover the decoder and the oracle.

## Current counter theorem

[SerialProfile](GraphCounts/SerialProfile.lean) proves `serial_counting` and `serial_language`. Each verifier has one finite decoder for all lengths. For each polynomial bound on the cost of a correct graph oracle, there are constants $C,d$ such that the decoder returns the correct answer with counter at most $C(n+1)^d$. The interpreter reads two bit strings, the program and the serialized answer prefix. It charges a round trip across every skipped word when accessing a stack operand. [SerialChecks](GraphCounts/SerialChecks.lean) exercises the direct compiler, arithmetic, interpolation and the packed store.

The interpreter portion is now simulated by the machine above. For the generator and the oracle, these counters still require separate machine implementations.

## Class-level statements

[UnaryCounting](GraphCounts/UnaryCounting.lean) states the results for all counting functions and languages defined by the unary verifier model. The theorem `unary_counting_prefix` produces a single decoder for all input lengths. For each n, any function agreeing with the graph counts on the specified prefix gives the same witness count. Theorem `unary_language_prefix` decides existence by testing positivity. See [FiniteDecoder](GraphCounts/FiniteDecoder.lean) for the array evaluator. A polynomial prefix alone does not imply a polynomial-time truth-table reduction.

## Binary postprocessing

[BitProfile](GraphCounts/BitProfile.lean) proves `unary_counting_binary`. For a fixed verifier, `D.emit n` is an explicit bit string. The same [interpreter](GraphCounts/BitProgram.lean) handles every verifier. Given this string and the true graph-count prefix in binary, it returns the canonical binary witness count. The theorem gives a bound of the form C(n+1)^d on the sum of the prefix charge, the bit length of the string and the stack evaluator work counter. The prefix charge allows any polynomially bounded cost per graph query. The evaluator counts unary stack offsets, literals, returned word lengths and the binary arithmetic traversal counters. The result does not bound the construction time of `D.emit` or prove a tape-machine simulation.

## Straight-line postprocessing

[StraightLine](GraphCounts/StraightLine.lean) proves `unary_counting_straight_line`. For each function in the formal unary counting model there is one finite decoder D. Given n, [D.compile](GraphCounts/Compile.lean) produces an arithmetic register program before reading any graph counts. On the true prefix its output is the witness count. Its gate count, arithmetic charge, sum of operand and result lengths, and binary traversal counters are polynomially bounded. [Register](GraphCounts/Register.lean) permits references to input slots, previous results and literals. [NewtonCode](GraphCounts/NewtonCode.lean) uses shared registers for the rows of the interpolation. [SumEnvelope](GraphCounts/SumEnvelope.lean) handles the change to an explicit list order.

The theorem bounds the generated computation. A polynomial-time uniformity proof for the generator remains open. A program per length with an unbounded generation time would be insufficient for the hardness theorem.

## Multitape verifiers

[ManyReduction](GraphCounts/ManyReduction.lean) proves the counting and decision counter theorems for verifiers with a fixed finite family of two-way infinite tapes. On each step the finite control reads all scanned symbols, writes one symbol per tape and moves each head independently. [TapePhases](GraphCounts/TapePhases.lean) simulates one step by three simultaneous stack rounds. For input length $n$, certificate length $q$ and time $t$, [ManyVerifier](GraphCounts/ManyVerifier.lean) constructs the single-tape verifier with time bound $3t(2(n+q)+3t+2)$ and the same accepting certificates.

## Finite-stack verifiers

[StackReduction](GraphCounts/StackReduction.lean) extends the reduction to fixed finite-control machines operating on any fixed finite family of stacks. A step reads every top symbol and performs an independent push, pop or idle action per stack. [SweepTime](GraphCounts/SweepTime.lean) simulates $t$ steps in $t(2b+t+2)$ single-tape steps for initial maximum depth at most $b$. [StackVerifier](GraphCounts/StackVerifier.lean) proves that each certificate is accepted exactly when its tape simulation accepts. This simulation applies to the source verifier.

## Unary verifier theorem

[UnaryReduction.lean](GraphCounts/UnaryReduction.lean) gives the main oracle identity. A `UnaryVerifier` has finite states and alphabet, polynomial certificate length and time, a semi-infinite single tape and absorbing halting states. The theorem `UnaryVerifier.decode_correct` proves that the concrete decoder on correct graph answers returns the number of accepting certificates. The theorem `UnaryVerifier.graph_prefix` bundles the identity with polynomial bounds for the number of graph queries and their total answer length. The direct implementation and its running time are treated in the main result above.

[DirectOracle](GraphCounts/DirectOracle.lean) gives an equivalent decoder with direct prefix lookups. [DirectWork](GraphCounts/DirectWork.lean) proves `UnaryVerifier.direct_profile`. The polynomial bound covers query count, correct answer length, raw target count, trial divisions for precomputed prime tables and the joint solver counters for selected cells. These counters exclude the bit cost of the integer primitives, data movement and the computation of the filters.

[StaticPlan](GraphCounts/StaticPlan.lean) separates fixed program data from the varying input. The theorem `UnaryVerifier.fixed_program` gives one record of finite tables, forbidden pairs, size parameters and binary groups for all input lengths. Given this record, `StaticPlan.run` is a Lean `def` that scans the raw box using the three varying lengths and the shared oracle. The construction of the record uses classical finite enumerations once per verifier. This theorem gives no practical size guarantee for the fixed record.

## First extraction step

[Reduction.lean](GraphCounts/Reduction.lean) proves `recoverA_correct`. For 0 ≤ c ≤ n put d = n − c. Given the graph counts at the 2d+1 positions returned by `query d`, the executable function `recoverWeight` returns the sum of 2^E over all permutations of n vertices with exactly c vertex cycles. Here E counts the actual orbits on unordered pairs. Every query is fixed before receiving any answers. The theorem `query_bound` bounds the largest index by 64(n+1)² + 2n.

The proof handles d = 0 using a(0). For d > 0 it reads the normalized layer at consecutive indices starting at 64(d+1)². Extending a permutation by fixed points preserves its normalized weight. Grouping by exact support gives the binomial expansion at **every** nonnegative argument, including those below the first query. Finite differences recover the coefficients. Evaluating at n and undoing the normalization gives A(n,c) directly. This proves the oracle identity in Lemma 3. The machine-level proof is in [LayerMachine](GraphCounts/LayerMachine.lean).

## Recovering a marked statistic

[OneLength.lean](GraphCounts/OneLength.lean) proves `GraphCounts.Mark.one_length`. For d > 0, c ≤ n, m ≤ c and f ≤ dc it recovers the weighted sum over actual permutations having c cycles, exactly m cycles of length d, and sum of gcd(d,x) equal to f over all cycle lengths x. Every cell uses the same finite family of graph counts, indexed by `Plan.oracleIndex`. The theorem assumes only the input ranges and correctness of these answers. Both tail estimates and the sample sizes have proofs.

The sampling plan deliberately uses generous polynomial bounds. With H = dc, δ = n + dc, B = 32(H+δ+1), S = dB+δ and t = 32(S+B+d+δ+c+1), it uses C = 64(t+1)² + j and N = n+d(C−c) for 0 ≤ j ≤ B. These parameters make the proof uniform at the cost of extremely large queries. They differ from the manuscript's choices.

## Joint marks and polynomial query bounds

[JointMarks.lean](GraphCounts/JointMarks.lean) proves `GraphCounts.Mark.Joint.joint_marks`, the joint version of Lemma 4. For a duplicate-free list L of positive lengths it recovers the weighted permutation sum subject to all multiplicities and gcd sums specified by m and f. The decoder accepts answers only on `queries L n c`. The query set does not depend on m or f.

[QueryBounds.lean](GraphCounts/QueryBounds.lean) proves that if n, c and the lengths are at most r and k is the length of L, then every query is at most `bound k r` and the number of distinct queries is at most `bound k r + 1`. For each fixed k the function `bound k` is a polynomial in r. This bound concerns the query set. It does not by itself certify the cost of evaluating the decoder.

## Counting permutation tuples

[TupleReduction.lean](GraphCounts/TupleReduction.lean) proves `Target.countTuples_correct`. Given admissible prime tags, the separation window, the required marks and correct graph counts on the finite query set, the decoder counts ordered tuples of permutations with prescribed group sizes, cycle counts, fixed-point counts and pairwise gcd sums. For merged size N and group scales sᵢ it multiplies the merged count by ∏ᵢ (nᵢ! sᵢ^cᵢ) before dividing by N!. The proof identifies the merged shapes in both directions and counts the permutations above each tuple of shapes. It also covers empty target classes.

[PrimePlan.lean](GraphCounts/PrimePlan.lean) discharges the tag and mark hypotheses. For total size r and k groups, set B = (2r²+1)2ᵏ + r + 2. At index i the decoder searches for the first prime in (m, 2m] with m = B^(2^i). Bertrand’s postulate guarantees success. The deduplicated list of marks has length at most 2k+2. The only hypothesis of `Target.recoverTuples_correct` is correctness of the answers on `tupleQueries n`. The query set depends on group sizes alone. This is an exact identity. The search bounds grow rapidly with k.

[TupleBounds.lean](GraphCounts/TupleBounds.lean) gives a polynomial Q(r) = `tupleBound k r` for each fixed number k of groups, where r is their total size. Every query index is at most Q(r), so there are at most Q(r)+1 distinct queries. The sum of the binary lengths of all distinct answers is at most (Q(r)+1)(Q(r)²+1). This bound excludes framing and intermediate arithmetic. It does not bound the time needed to evaluate the decoder.

## Reproduce

Install Lean through elan. From this directory run

```sh
lake exe cache get
sh check.sh
```

The project pins Lean and Mathlib to v4.24.0. The first command retrieves Mathlib's compiled dependencies. The script builds the library and reports the axioms of selected theorems using [Audit.lean](Audit.lean). Only the standard Lean axioms of propositional extensionality, classical choice and quotient soundness occur in the audit. Hypotheses of theorems are visible in their types and will not be listed as axioms.

An optional executable test uses Python 3.9 or later and its standard library. After building, run `python3 tests/check_decoder.py` for orders zero through six or `python3 tests/check_decoder.py 12` for a longer run. Add `--short` to test the reduced schedule. [The test](tests/check_decoder.py) generates the sampled bits by cycle-type expansions and compares the Lean decoder with a direct Burnside average at each target order. It fills unused positions with ones. The equivalence to actual bits of the large scaled counts is proved in Lean. The test does not enumerate graphs at those large orders.

## What has been checked

| File | Mathematical content |
| --- | --- |
| [Burnside](GraphCounts/Burnside.lean) | Simple graphs on Fin n as Boolean functions on two-element subsets. Equality in the quotient agrees with relabeling. Fixed graphs correspond to Boolean functions on pair orbits. This proves the permutation sum and the exact n! witness multiplicity. |
| [Prefix](GraphCounts/Prefix.lean) | Splitting the actual permutation sum at a binary position. Omitting the low terms changes the raw quotient by at most one. An exact carry criterion is proved. |
| [Cycles](GraphCounts/Cycles.lean) | The equivalence closure of one step agrees with the action of the cyclic subgroup. Burnside averaging over this subgroup proves that a permutation of deficit d moves at most 2d points. |
| [Layers](GraphCounts/Layers.lean) and [Extract](GraphCounts/Extract.lean) | Grouping the actual permutation sum by deficit, numerical tail bounds and base-two extraction in Lemma 3. The intermediate `Estimates` structure separates the combinatorics from the arithmetic. |
| [Support](GraphCounts/Support.lean), [Stable](GraphCounts/Stable.lean) and [Unconditional](GraphCounts/Unconditional.lean) | An injection into tuples bounds the stratum size. Averaging fixed-edge inequalities proves all remaining estimates. For d ≥ 1 and 64(d+1)² ≤ n ≤ 64(d+1)² + 2d, `read_layer` extracts the normalized deficit-d sum from a(n) with no further hypotheses. |
| [Extension](GraphCounts/Extension.lean) and [Expansion](GraphCounts/Expansion.lean) | Cyclic subgroup equivalence under extension, fixed edges split into transpositions and fixed endpoints, normalized weight invariance, and the exact support sum. |
| [Interpolation](GraphCounts/Interpolation.lean) and [Reduction](GraphCounts/Reduction.lean) | Finite-sample interpolation with cached differences, factorial-based binomial evaluation, exact decoding, and the query bound. |
| [Anchors](GraphCounts/Anchors.lean) | On cycle lists, the identity 2E + o = G, the energy change on restoring marked cycles, the residual length bound, and the large-residual energy inequality. |
| [Marked](GraphCounts/Marked.lean) | Clearing factorial and power-of-two denominators, ordering the digits and recovering the table by finite differences. `markedDecoder_correct` assumes the scaled sum identity, digit bounds and two separate tail bounds. |
| [Dilation](GraphCounts/Dilation.lean) | Divisibility test, multiplicities, centralizer factors, gcd sums, odd-cycle counts and energy under dilation. The finite-set histogram theorem removes exponential weights when the radix exceeds the set size. |
| [ClassSize](GraphCounts/ClassSize.lean) | Connects the recursive centralizer factor to Mathlib's conjugacy class cardinality, including fixed points. |
| [FixedPairs](GraphCounts/FixedPairs.lean) | Counts the two endpoints of each swapped edge and relates the fixed-pair count to fixed vertices of p and p². |
| [Periods](GraphCounts/Periods.lean) and [CycleBridge](GraphCounts/CycleBridge.lean) | Periodic fixed-point sums and cyclic averaging prove that the list energy is the actual number of edge orbits. This holds in any ordering of the full cycle partition. |
| [Partitions](GraphCounts/Partitions.lean) | The full conjugacy class formula, including fixed points. `A_partition` identifies the sum recovered from the oracle with the weighted integer-partition sum. |
| [Residual](GraphCounts/Residual.lean) and [Restore](GraphCounts/Restore.lean) | Bijection deleting all marked cycles. `anchor_identity` proves the exact sum over residual size and gcd loss with cleared denominators. `same_diagonal` proves that the residual totals agree when the number of marked cycles varies at fixed offset. |
| [Scales](GraphCounts/Scales.lean) and [Split](GraphCounts/Split.lean) | The scaled terms form the exact digit expansion plus two nonnegative tails. |
| [Budget](GraphCounts/Budget.lean), [SmallTail](GraphCounts/SmallTail.lean), [LargeEnergy](GraphCounts/LargeEnergy.lean) and [LargeTail](GraphCounts/LargeTail.lean) | Bounds on the digits, a count of residual shapes, and the two strict half-unit estimates. |
| [Window](GraphCounts/Window.lean), [RecoverMark](GraphCounts/RecoverMark.lean) and [OneLength](GraphCounts/OneLength.lean) | Explicit sample sizes, composition with graph queries, and correctness for one marked length. |
| [Slice](GraphCounts/Slice.lean) and [Restrict](GraphCounts/Restrict.lean) | An arbitrary residual filter and its complement have nonnegative rounding errors whose sum is less than one. This proves the filtered decoder correct. |
| [Shift](GraphCounts/Shift.lean), [JointMarks](GraphCounts/JointMarks.lean) and [QueryBounds](GraphCounts/QueryBounds.lean) | Shift previous gcd constraints, iterate the filtered reduction and bound the nonadaptive query set by a polynomial for a fixed number of marks. |
| [ComputedRows](GraphCounts/ComputedRows.lean) | For m positive values, c rows and k coordinates, any r ≥ m+(c+1)(2ᵏ+2k+4) suffices for the computed labels. For positive lengths the mass and score tests characterize valid encodings. Each score is recovered from the two computed prime prefixes. |
| [MatrixRows](GraphCounts/MatrixRows.lean) | The target detects the prescribed prime prefixes exactly. Subtracting their matrix entries gives the scores that characterize valid rows, including repeated lengths. |
| [MatrixPartition](GraphCounts/MatrixPartition.lean) | For cells with different row counts, the diagonal, off-diagonal and total cardinality tests force a partition of the given code universe. |
| [BinaryGroups](GraphCounts/BinaryGroups.lean) | For a data group on two distinct coordinates the cycle and diagonal matrix tests recognize the graph of a unique permutation. One graph-query menu counts assignments satisfying these tests and all supplied projected clauses simultaneously. |
| [ClausePairs](GraphCounts/ClausePairs.lean) | Compiles each allowed truth vector and atom index to the forbidden pair with the opposite bit. For supplied schema inclusions and label bijections, one menu counts assignments satisfying every listed clause, including clauses that share atom tables. |
| [ForbiddenPairs](GraphCounts/ForbiddenPairs.lean) | Every concrete assignment has a fitting target. For any finite list of forbidden group pairs, a single graph-query menu counts exactly the assignments with no forbidden pair of rows agreeing on all shared coordinates. |
| [ColoredClauses](GraphCounts/ColoredClauses.lean) | Compiles named clause specifications to forbidden pairs on a single numbered layout. Decoding is bijective and every occurrence of a named relation uses the same function. One graph-query menu counts exactly the typed labelings satisfying the supplied specifications. |
| [ColoredTables](GraphCounts/ColoredTables.lean) | Compiles a finite family of bounded coordinate schemas, each with its own finite row-label type, into one layout sharing the prefix groups. Typed row colorings correspond bijectively to assignments. One graph-query menu counts the colorings passing a supplied numerical predicate. |
| [TableFibers](GraphCounts/TableFibers.lean) | Typed rows are in bijection with the row codes of each schema. For any two relation groups of a fitting target, dividing their matrix entry by the floor product counts exactly the pairs of assigned rows agreeing on all shared coordinates. The common radius supplies the width bound. |
| [TriangleScores](GraphCounts/TriangleScores.lean) | For each ordered triple of roles, tests on the projections xy, yz and xz enforce triangle closure. When the denominator is at least 6(m⁵+1), closure is equivalent to a unique allowed truth labeling per triple with all forbidden-pair scores zero. |
| [LinkScores](GraphCounts/LinkScores.lean) | For a binary table encoded on distinct coordinates, the cycle count and diagonal gcd score recognize exactly the graphs of permutations. `target_link_iff` expresses this test in terms of the realized joint target. |
| [LinkTables](GraphCounts/LinkTables.lean) | A binary table on an m-element domain is the graph of a unique permutation exactly when it has m rows and both projections are injective. Triangle closure corresponds to composition. The number of coherent binary table families on k+1 roles is (m!)ᵏ. |
| [ArgumentLinks](GraphCounts/ArgumentLinks.lean) | For coherent coordinate bijections, each occurrence has a unique copy of its storage relation. A common-domain universal constraint is equivalent to its guarded version on separate variable and argument positions, including repeated arguments and equality atoms. |
| [TruthCells](GraphCounts/TruthCells.lean) | When each atom reads a coordinate subset, the universal Boolean constraint holds exactly when there is a unique labeling by allowed truth vectors passing all opposite-cell zero tests. Under the stated width bound, each quotient of gcd scores counts the forbidden pairs exactly. For a realized target containing the specified cells, `matrix_zero_iff_consistent` tests all projections directly on its matrix entries. |
| [TableBounds](GraphCounts/TableBounds.lean) | A uniform group budget covers all assignments and auxiliary prefixes. `Tables.count_unbounded` removes the size restriction from the counted predicate. The number of distinct graph queries is polynomial in the domain size for fixed coordinate and cell counts. |
| [ConcreteScheme](GraphCounts/ConcreteScheme.lean) | For positive domain size m and coordinate bound K, construct the exact row universes, two auxiliary groups per coordinate and a common search radius polynomial in m for fixed K. `Tables.count_tables` counts assignments under a supplied group size bound and extra predicate with no scheme readiness premise. |
| [LayoutComplete](GraphCounts/LayoutComplete.lean) | For exact code universes, correct prefix endpoints and sufficient capacity and width, `Scheme.check_iff` proves that the numerical filter accepts exactly the valid layouts among realized targets. `Scheme.count_filtered` counts bounded assignments satisfying the extra predicate alone. |
| [LayoutFilter](GraphCounts/LayoutFilter.lean) | For a scheme specifying auxiliary prefixes and row universes containing the codes, `Scheme.valid` derives layout validity from numerical tests. `Scheme.count_checked` counts joint assignments passing these tests and a further Boolean predicate within a given size bound. |
| [RelationSum](GraphCounts/RelationSum.lean) | For multiple relations with fixed auxiliaries, `Layout.count_box` counts assignments across all accepted bounded targets under the layout validity hypothesis. Sorted auxiliary shapes give an executable correction. For k groups of size at most r, at most `tupleBound k (k*r) + 1` graph queries are needed. |
| [Relations](GraphCounts/Relations.lean) | Each relation has its own row universe and group labels. Other groups have fixed auxiliary shapes. For a fixed target, if all accepted shape families respect this layout, `Layout.count_relations` recovers the joint assignment count with one centralizer correction. Its auxiliary weight uses a noncomputable list representative. |
| [TargetBox](GraphCounts/TargetBox.lean) | With k groups of size at most r, every realizable target occurs in a box of at most (r+1)^(3k)(r²+1)^(k²) entries. For any Boolean filter satisfying partition coverage, `Row.count_box` counts the assignments meeting some accepted bounded target exactly once. |
| [TargetSum](GraphCounts/TargetSum.lean) | For one partition, sum over any finite collection of distinct size and statistic targets satisfying the coverage condition. Each matching assignment contributes once. The shared query set obeys the same polynomial index and cardinality bounds as one target at the maximum total size. This does not bound the cost of enumerating the targets. |
| [CellCounting](GraphCounts/CellCounting.lean) | For one partition and one fixed target, assuming every accepted shape family partitions the given row codes, `Row.matchingEquiv` identifies those families with assignments satisfying the size and joint statistics. `Row.count_assignments` recovers their count from finite graph answers, including the centralizer correction. |
| [BandSearch](GraphCounts/BandSearch.lean) | Executable bounded search over endpoint pairs and increasing enumeration of the selected primes. The labels are injective and satisfy `Narrow`. At fixed coordinate bound the candidate count is polynomial, though the explicit list is impractically large. |
| [RowScales](GraphCounts/RowScales.lean) | For m ≤ r, choose D = 2^(⌊log₂(r+1)⌋+8) and B = D⁴. Disjoint bands at scales B^(2ʲ) give globally injective prime labels satisfying `Narrow`. For j ≤ k, endpoints are at most 2(256(r+1))^(4·2ᵏ). The enumeration is existential. |
| [PrimeDensity](GraphCounts/PrimeDensity.lean) | An elementary central binomial coefficient bound gives more than 2ᵗ primes in (X,2X] for X = 2^(2t) and 8(2t+1) ≤ 2ᵗ. For positive D dividing X and Dm ≤ 2ᵗ, this yields exactly m consecutive primes in a band of relative width at most 1/D. |
| [PrimeBuckets](GraphCounts/PrimeBuckets.lean) | If [X, X+D⌊X/D⌋) contains more than Dm primes and D is positive, a subinterval [l,r) contains exactly m consecutive primes with Dr ≤ (D+1)l. The segment gcd score is the difference of the two prefix scores. |
| [PrimePrefix](GraphCounts/PrimePrefix.lean) | The minimum self-score characterizes pairwise coprimality. Given the prefix length and sum, positive lengths without fixed points at this minimum are exactly the primes below the cutoff, up to permutation. Subtraction recovers the segment score when the larger prefix consists of the smaller prefix and the segment. |
| [RowComplete](GraphCounts/RowComplete.lean) | Under explicit prime, scale and width conditions, positive cycle lengths encode rows if and only if the strict upper mass bound and all segment score tests hold. No separate lower mass test is needed. |
| [RowSoundness](GraphCounts/RowSoundness.lean) | With distinct prime labels, interval separation and the mass bounds, `Row.rows_of_scores` derives valid rows directly from segment gcd scores. Pairwise coprimality proves divisibility by the entire product of hits. `Row.mass_cap` derives the exponent cap from the stricter mass test and scale bounds. |
| [RowEvents](GraphCounts/RowEvents.lean) | For an indexed prime segment, subtracting the number of pairs from G gives the sum of p−1 over divisibility incidences. Under the interval gap condition the score test is equivalent to the required column total, even for repeated cycle lengths. |
| [RowRigidity](GraphCounts/RowRigidity.lean) | Given incidence totals, product divisibility, label lower bounds and two mass bounds, `Row.valid_rows` forces exactly one value per coordinate and no residual factor. Pure dyadic weights suffice here. The largest weight exceeds the sum of all smaller weights, so it can occur at most once per row. Its column total forces equality everywhere. Removing that column gives the induction step. |
| [RowPartition](GraphCounts/RowPartition.lean) | For valid indexed rows with the prescribed total cardinality and interval bounds, the diagonal and off-diagonal gcd tests force a duplicate-free partition and determine its centralizer product. `Row.cellsEquiv` identifies partitions into labeled cells with functions assigning one cell to each valid code. |
| [RowIntervals](GraphCounts/RowIntervals.lean) | For distinct prime labels in [Lᵢ, (1+1/D)Lᵢ] with Lᵢ ≥ D, integer product estimates prove exact agreement recovery when D ≥ 2(h+1)(ab+1), where h counts shared coordinates and a,b are table sizes. For equal schemas a zero quotient is equivalent to disjoint encoded supports. |
| [RowCodes](GraphCounts/RowCodes.lean) | Given distinct primes for coordinate-value pairs, divisibility recovers each entry and the gcd of two codes is exactly the product on matching shared coordinates. Under explicit full-product, proper-subset and total error bounds, `Row.agreement_floor` recovers the number of agreeing ordered pairs from G, including repeated rows. |
| [RowWeights](GraphCounts/RowWeights.lean) | Self-agreement equals row count exactly for duplicate-free lists. For disjoint cells covering a fixed row universe, the product of centralizer sizes equals the product of all row codes. With constant block weights, `Target.recoverBlocks_correct` recovers the number of shape families from graph answers by a single exact division. |
| [TupleBounds](GraphCounts/TupleBounds.lean) | Polynomial bounds for tuple query indices, query count and total answer bits at fixed arity. |
| [PrimePlan](GraphCounts/PrimePlan.lean) | Construct all prime tags and marks by bounded search and recover tuple counts from graph answers alone. |
| [TupleFibers](GraphCounts/TupleFibers.lean) and [TupleReduction](GraphCounts/TupleReduction.lean) | Count actual permutation tuples by cycle shape and prove the normalized finite-query decoder correct. |
| [AllCells](GraphCounts/AllCells.lean) | A finite enumeration over the marked coordinates and the orbit count covers every permutation of the specified cycle count. Under the stated tag and mark hypotheses, `Target.countMerged_correct` counts exactly the merged permutations realizing a prescribed joint target using finite graph-count answers. |
| [MixedFilter](GraphCounts/MixedFilter.lean) | The executable predicate `Target.accepts` checks coverage, group cycle counts, fixed points and the entire symmetric gcd matrix. On any supplied selection with the required marks, `selected_iff` identifies exactly the permutations retained by the filter with those in the original selection realizing the target. |
| [CellSum](GraphCounts/CellSum.lean) | A single finite set of graph queries serves all cycle counts and any supplied selection of valid, distinct histogram cells. `readAll_correct` proves that summing the decoded answers counts the union of the selected permutation classes exactly once. |
| [CellStatistics](GraphCounts/CellStatistics.lean) | For any merged type in a histogram cell marked at 2, all primes and all group scales, recover the group cycle counts, fixed-point counts and mixed matrix digits from the cell data. The coverage score also depends only on that data. |
| [ScoreImage](GraphCounts/ScoreImage.lean) | On positive cycle lists with the prescribed vertex total, the prime-mark score accepts exactly the merged image of the target group sizes, up to reordering. Each group cycle count is the number of occurrences missing its prime. |
| [Cover](GraphCounts/Cover.lean) | A prime-only coverage test. For each tag q the number of cycles missing q is (qc − F_q)/(q−1). Below the full tag product every positive length misses at least one prime. Equality of the total misses and c is equivalent to coverage by the group scales. `sizes_from_score` then recovers the target group sizes. This avoids totient inversion for the coverage step. |
| [GroupSizes](GraphCounts/GroupSizes.lean) | Modular projection recovers every group size from the total. For distinct primes exceeding the sum of target sizes, the tag-scale coprimality and strict product bound follow. Covered positive cycle lists of the prescribed total split into groups of exactly the target sizes. |
| [JointClass](GraphCounts/JointClass.lean) | One exact division converts the sum over the merged image of any finite family of type tuples to the sum of products of class sizes, for prescribed group sizes and cycle counts. |
| [ReverseMerge](GraphCounts/ReverseMerge.lean) | Splitting by the unique missing tag and dividing by the group scale inverts merging up to permutation. Coverage by group scales, positivity, the strict product bound and tag-scale coprimality imply admissibility. |
| [MergeCount](GraphCounts/MergeCount.lean) | With distinct prime tags larger than the cycle lengths, nondivisibility by a tag identifies its group. Merging is injective up to reordering cycles. `tuple_count` gives the exact class-size normalization for each tuple of types. |
| [TagScales](GraphCounts/TagScales.lean) | For distinct prime tags larger than all cycle lengths and satisfying the interval bounds, `merged_decode` reads the upper triangle directly from twice the merged energy plus its odd-cycle count. Every pair of listed indices occurs exactly once. |
| [Cells](GraphCounts/Cells.lean) | Distinct upper-triangular cells retain distinct tag sets. Positive cycle lengths and group sizes at most n bound the digits by 2n². Under the tag interval assumptions, sorting and division recover all cells from the product-weighted sum in any input order. |
| [Separation](GraphCounts/Separation.lean) | Subset exponents are unique. For supplied tags in the prescribed intervals and a sufficiently large base, merge sorting distinct retained-factor sets gives separated product weights. `sorted_decode` proves exact recovery for bounded digits. |
| [Mixed](GraphCounts/Mixed.lean) | For any number of groups satisfying explicit pairwise coprimality conditions, the merged energy encodes the diagonal and cross-group gcd sums. A separate greedy division theorem recovers digits for a supplied list of sufficiently separated weights. |
| [JointHistogram](GraphCounts/JointHistogram.lean) | `unweighted_correct` recovers actual permutation counts by edge-orbit number and all requested marked statistics directly from finite graph answers. Include 1 and 2 in the mark list and set f(1) = c. Scaling each mark e to te preserves multiplicities and multiplies gcd sums by t. The quadratic odd dilation t = 2n²+1 suffices without primality. |
| [OrbitHistogram](GraphCounts/OrbitHistogram.lean) | Exact digit extraction counts actual permutations by edge-orbit number in any fixed odd-count class. The refined version takes an explicit predicate transport equivalence on dilated types. |
| [Unweight](GraphCounts/Unweight.lean) | Dilation is injective on cycle multisets. Its image consists precisely of the types satisfying the maximal gcd sum. For any fixed odd-cycle count, `unweight_sum` proves exact normalization of the class sum in one division. |
| [OneMark](GraphCounts/OneMark.lean) | Alternative to the support filter in Lemma 5. For supplied prime tags it proves the gcd threshold in both directions, uniqueness of a tag and recovery of bounded vectors by congruences. |
| [Decode](GraphCounts/Decode.lean) | The shifted statistic in Lemma 4, arbitrary-length base expansion, modular peeling under an injectivity hypothesis, and the agreement floor in Lemma 6 under explicit error bounds. |
| [TapeBoundary](GraphCounts/TapeBoundary.lean) | For a supplied witness tape, a head starting at the first position and acceptance by control state, universal cell tests enforce both boundary rows and preserve the exact accepting-witness count. |
| [UniversalSteps](GraphCounts/UniversalSteps.lean) | A universal implication from the old head forces the new state at its destination and an empty head field everywhere else. With validated time and space markers and supplied initial and acceptance conditions, these grid constraints have exactly one solution per accepting witness. |
| [CopyClause](GraphCounts/CopyClause.lean) | On disjoint storage and occurrence coordinates, two relation atoms and one link atom per argument enforce copy consistency by zero conflict scores. The copied relation and its truth partition together have multiplicity one. |
| [SharedRows](GraphCounts/SharedRows.lean) | Coherent role permutations commute with row restriction. Link-guarded comparisons force a unique copy under each coordinate bijection. The four-coordinate tape clause retains its unique truth extension after transport. |
| [DistinctLinks](GraphCounts/DistinctLinks.lean) | On six roles, identity diagonals, off-diagonal matchings and triangles on distinct roles suffice for full coherence. The corresponding Boolean row tables, including unary diagonal schemas, have exact multiplicity (m!)⁵. |
| [NamedGroups](GraphCounts/NamedGroups.lean) | One menu enforces projected clauses, exact color counts and permutation tests on named tables. The decoded functions used by all three checks coincide. |
| [LinkLayout](GraphCounts/LinkLayout.lean) | The grid, its copies, the six identity diagonals, the 30 permutation checks and the distinct-role triangles use a single numbered layout. Every counted labeling has coherent links. For a coherent family the triangle labels are unique. Source tables are still free. |
| [JointSemantics](GraphCounts/JointSemantics.lean) | For fixed coherent links and source predicates encoding a given tape grid, a legal grid has exactly one valid joint labeling. Conversely such a labeling implies grid legality. All valid labelings are determined by their source and link data. |
| [JointCount](GraphCounts/JointCount.lean) | Recover the order and input from source rows. Ordered computations with coherent links contribute exactly (m!)^6 assignments per accepting tape, conditional on source consistency. |
| [SourceRules](GraphCounts/SourceRules.lean) | Universal Boolean tests and three cardinalities characterize ordered source data on a common domain, including clamped tape movement. |
| [SourceRead](GraphCounts/SourceRead.lean) | Decode link-renamed source and order rows, preserve marker sizes and prove the order witnesses are unique. |
| [SourceLayout](GraphCounts/SourceLayout.lean) | Compile the common-domain rules into one projected source clause. Forgetting its truth labels and the five auxiliary tables is bijective on feasible assignments. |
| [TapeOracle](GraphCounts/TapeOracle.lean) | Recover accepting tape counts from a nonadaptive prefix of exact unlabeled graph counts, with polynomial bounds on indices and total answer bits. |
| [Certificate](GraphCounts/Certificate.lean) | Two downward-closed tracks of prescribed sizes encode exactly one padded initial tape per binary certificate. Work symbols may lie outside the input alphabet. |
| [CertificateCount](GraphCounts/CertificateCount.lean) | Restrict the factorial multiplicity identity to initial tapes encoding certificates for a fixed unary input and witness length. |
| [TrackClause](GraphCounts/TrackClause.lean) | Read two initial symbols and their relative order from existing tables. The projected test with prescribed sizes forces both prefix masks uniquely. |
| [TrackLayout](GraphCounts/TrackLayout.lean) | Extend the layout by the two prefix masks and their truth partition. The resulting assignments count accepting binary certificates with multiplicity (m!)^6. |
| [CertificateOracle](GraphCounts/CertificateOracle.lean) | For prescribed unary input and certificate lengths, recover the exact accepting witness count from graph counts. Bound the prefix, total answer bits and raw target enumeration polynomially. |
| [InfiniteTape](GraphCounts/InfiniteTape.lean) | Simulate a semi-infinite tape up to the time bound. Absorbing halting states preserve acceptance during padding. |
| [UnaryReduction](GraphCounts/UnaryReduction.lean) | Package the semi-infinite unary verifier, explicit graph-prefix decoder and polynomial query and answer-length bounds. |
| [InterpolationBounds](GraphCounts/InterpolationBounds.lean) | Bound cached differences, coefficients, partial sums and first-stage extraction numerators. Row operation counts treat binomial arithmetic separately. |
| [RefineBounds](GraphCounts/RefineBounds.lean) | Bound the sizes of scaled samples, divisor operands, interpolation sums and refinement numerators for a single marked-cycle step. |
| [JointWork](GraphCounts/JointWork.lean) | An instrumented joint solver materializes the sample vectors. For fixed depth its number of calls, oracle reads and Newton row operations is polynomial. This is a unit-cost bound. |
| [TupleWork](GraphCounts/TupleWork.lean) | Sum the joint solver cost across every histogram cell, cycle count and accepted target, including cells skipped by the actual filters. The resulting unit-cost charge is polynomial. |
| [JointTrace](GraphCounts/JointTrace.lean) | Each reachable recursive call retains valid shifted targets and correct answers. One polynomial envelope bounds the scaled inputs across the whole recursion tree. |
| [HistogramTrace](GraphCounts/HistogramTrace.lean) | Instantiate the uniform scaled-sample bound for every histogram cell and target of a unary verifier, across all recursive branches. |
| [DigitBounds](GraphCounts/DigitBounds.lean) | Uniform polynomial bit bounds for the numerator, denominator and digit offset used to undo dilation. |
| [NormalizeBounds](GraphCounts/NormalizeBounds.lean) | Bound the merged permutation count, tuple normalization and fixed auxiliary correction factors before integer division. |
| [VerifierBounds](GraphCounts/VerifierBounds.lean) | Apply both normalization bounds to every verifier target and bound arbitrary partial sums of the final nonnegative count. |
| [PrimeWork](GraphCounts/PrimeWork.lean) | Bound the trial divisions for the coordinate bands and tuple tags by polynomials in the unary input. |
| [DirectOracle](GraphCounts/DirectOracle.lean) | Direct prefix lookups replace recursive query-set membership tests. The instrumented decoder agrees with the original for arbitrary answer vectors. |
| [DirectWork](GraphCounts/DirectWork.lean) | Combine the selected-cell joint charges and prime search bounds with the direct decoder identity. |
| [FilterBounds](GraphCounts/FilterBounds.lean) | Control mixed-radix decoding, coverage scores and matrix digits before filtering, even for unrealizable candidates. |
| [RawEvaluation](GraphCounts/RawEvaluation.lean) | Evaluate the verifier decoder by a rectangular scan of raw targets, with polynomial bounds on arbitrary partial sums. |
| [LayoutBounds](GraphCounts/LayoutBounds.lean) | Bound coordinate products, radii, row tests and score operands for arbitrary symmetric targets before selection. |
| [OracleComposition](GraphCounts/OracleComposition.lean) | Combine unary query writing, graph evaluation and answer lengths with the verified resource estimates under one polynomial envelope. |
| [StaticPlan](GraphCounts/StaticPlan.lean) | Compile a constant finite program per verifier. Its evaluator takes three lengths and a shared oracle and scans the numerical target box. |
| [FiniteDecoder](GraphCounts/FiniteDecoder.lean) | Encode length parameters as finite expressions. The evaluator consumes a natural input and a graph-count array and ignores every entry outside the prescribed prefix. |
| [UnaryCounting](GraphCounts/UnaryCounting.lean) | Derive class-level prefix identities for unary verifier counting functions and existential languages. |
| [ArithmeticCost](GraphCounts/ArithmeticCost.lean) | A quadratic operand-length charge model for elementary arithmetic and verified traces for powers and factorials. This is a cost convention, not a Lean runtime bound. |
| [ChooseCost](GraphCounts/ChooseCost.lean) | Compute binomial coefficients with a verified arithmetic trace and a polynomial bit-sensitive charge, including all factorials. |
| [DotCost](GraphCounts/DotCost.lean) | Bound the arithmetic trace of a full Newton sum, including binomial computation and partial sums. |
| [NewtonCost](GraphCounts/NewtonCost.lean) | Bound a full reconstruction trace by a polynomial in the degree, shift and sample bit bound, under the quadratic arithmetic charge. |
| [SampleCost](GraphCounts/SampleCost.lean) | Trace the factorial, shifts and modular reduction of each graph sample. |
| [WeightCost](GraphCounts/WeightCost.lean) | Bound the total arithmetic charge of reconstruction and rescaling for one weight. |
| [ScalarCost](GraphCounts/ScalarCost.lean) | Compose polynomial bounds for traced scalar operations, factorials, powers and pairs. |
| [ExponentCost](GraphCounts/ExponentCost.lean) | Prove numerical bounds for exponents and factorial arguments. |
| [BlockCost](GraphCounts/BlockCost.lean) | Charge both divisions and the residue in a marked digit extraction. |
| [RestoreCost](GraphCounts/RestoreCost.lean) | Bound the multiplier, restoration denominator and final division. |
| [RefineCost](GraphCounts/RefineCost.lean) | Compose all marked digits, cached interpolation and restoration at an internal node. |
| [JointCost](GraphCounts/JointCost.lean) | Prove a polynomial arithmetic bound for all numerical kernels in a valid recursive call. |
| [DigitCost](GraphCounts/DigitCost.lean) | Trace the reversal of dilation and extraction of a histogram digit. |
| [HistogramCost](GraphCounts/HistogramCost.lean) | Sum recursive and digit charges over the cells retained by a target. |
| [SumCost](GraphCounts/SumCost.lean) | Account for each addition in sums of nonnegative outputs. |
| [MergeCost](GraphCounts/MergeCost.lean) | Include the cell and row additions in the histogram bound. |
| [NormalizeCost](GraphCounts/NormalizeCost.lean) | Trace fixed products and the two cancellations after merging. |
| [FamilyCost](GraphCounts/FamilyCost.lean) | Prove polynomial total cost over accepted verifier targets including additions. |
| [NumericalProfile](GraphCounts/NumericalProfile.lean) | Combine witness-count correctness and polynomial numerical charge on a correct prefix. |
| [Enumeration](GraphCounts/Enumeration.lean) | Build complete duplicate-free lists for finite products and dependent tables. |
| [ScanLists](GraphCounts/ScanLists.lean) | Enumerate all raw boxes and all histogram indices and bound their lengths. |
| [ListDecoder](GraphCounts/ListDecoder.lean) | Replace histogram, cycle and target sums by explicit list scans. |
| [TableWork](GraphCounts/TableWork.lean) | Bound intermediate dependent-product tables under nonempty coordinate alphabets. |
| [ListWork](GraphCounts/ListWork.lean) | Bound list construction charges for Cartesian products and dependent grids. |
| [ScanWork](GraphCounts/ScanWork.lean) | Prove polynomial construction charges for both variable search spaces. |
| [ScanProfile](GraphCounts/ScanProfile.lean) | Combine explicit list decoding with construction, visit and numerical bounds. |
| [BinaryWords](GraphCounts/BinaryWords.lean) | Represent natural numbers as little-endian bit lists and prove canonicalization. |
| [Ripple](GraphCounts/Ripple.lean) | Verify the ripple carry and borrow identities on arbitrary words. |
| [BinaryAdd](GraphCounts/BinaryAdd.lean) | Prove correctness of addition, comparison and truncated subtraction. |
| [BinaryMul](GraphCounts/BinaryMul.lean) | Bound shift-and-add multiplication by a quadratic number of word-list cases. |
| [BinaryDiv](GraphCounts/BinaryDiv.lean) | Verify binary long division with the natural-number zero-divisor conventions. |
| [BinaryWork](GraphCounts/BinaryWork.lean) | Relate canonical binary arithmetic to the charge on arbitrary event lists. |
| [JointEvents](GraphCounts/JointEvents.lean) | Retain the charged arithmetic events of every recursive call. |
| [FamilyEvents](GraphCounts/FamilyEvents.lean) | Preserve the event log through all histogram and family sums. |
| [EventProfile](GraphCounts/EventProfile.lean) | Bound binary word volume and traversal counts for the numerical event log. |
| [Register](GraphCounts/Register.lean) | Define typed straight-line arithmetic programs and verify register substitution and sequencing. |
| [Fanout](GraphCounts/Fanout.lean) | Share earlier outputs and add exact evaluation costs under branching and sequencing. |
| [Tabulate](GraphCounts/Tabulate.lean) | Construct vectors of register outputs and prove additive cost and scalar composition. |
| [LinearCode](GraphCounts/LinearCode.lean) | Compile Newton linear forms and forward differences with exact row sharing. |
| [NewtonCode](GraphCounts/NewtonCode.lean) | Verify a straight-line Newton interpolator with shared intermediate rows. |
| [SampleCode](GraphCounts/SampleCode.lean) | Compile sample normalization and weight rescaling with fixed literals. |
| [WeightCode](GraphCounts/WeightCode.lean) | Recover one cycle stratum by a fixed register program with polynomial arithmetic charge. |
| [MarkedCode](GraphCounts/MarkedCode.lean) | Compile marked digit extraction and restoration from the selected coefficient. |
| [RefineCode](GraphCounts/RefineCode.lean) | Connect shared row inputs to one compiled refinement node. |
| [JointCode](GraphCounts/JointCode.lean) | Compile a whole recursive call and prove correctness and a polynomial gate bound. |
| [SumEnvelope](GraphCounts/SumEnvelope.lean) | Allow a change of summation order with an explicit polynomial cost bound. |
| [SumCode](GraphCounts/SumCode.lean) | Compile sums in any duplicate-free order and control their arithmetic cost. |
| [MergeCode](GraphCounts/MergeCode.lean) | Compile selected histogram cells in explicit list order with a polynomial cost transfer. |
| [FamilyCode](GraphCounts/FamilyCode.lean) | Enumerate accepted targets and compile both normalization stages. |
| [Compile](GraphCounts/Compile.lean) | Compile the static plan and replace every oracle reference by a prefix input or zero. |
| [StraightLine](GraphCounts/StraightLine.lean) | Prove polynomial gate and numerical bounds for compiled unary counting on true prefixes. |
| [StackCode](GraphCounts/StackCode.lean) | Lower register programs to executable stack code with unary offsets and binary literals. |
| [StackWork](GraphCounts/StackWork.lean) | Charge instruction storage, literal and stack access, result copying and binary operation traversals. |
| [BitProgram](GraphCounts/BitProgram.lean) | Encode stack programs as binary strings and prove streaming interpreter correctness. |
| [BitProfile](GraphCounts/BitProfile.lean) | Bound emitted code length, stack work and polynomially charged graph queries together. |
| [BinaryChecks](GraphCounts/BinaryChecks.lean) | Run executable arithmetic and interpreter regression checks during the build. |
| [CheckCost](GraphCounts/CheckCost.lean) | Charge scalar comparisons and conjunctions, including the untaken side of short circuits. |
| [MatrixCheck](GraphCounts/MatrixCheck.lean) | Check all mixed-radix matrix digits with charged division, remainder and equality tests. |
| [TargetCheck](GraphCounts/TargetCheck.lean) | Bound each target predicate including coverage, cycle, fixed-point and matrix tests. |
| [CellCheck](GraphCounts/CellCheck.lean) | Combine feasibility and target tests uniformly over arbitrary raw histogram cells. |
| [FilterProfile](GraphCounts/FilterProfile.lean) | Sum the numerical predicate fees over all histogram candidates. |
| [PrimeCheck](GraphCounts/PrimeCheck.lean) | Charge primality tests and complete tag searches with operand-sensitive fees. |
| [TagSetup](GraphCounts/TagSetup.lean) | Bound base arithmetic, prime scans and all tag computations per target. |
| [ScaleSetup](GraphCounts/ScaleSetup.lean) | Compute the group scales, matrix weights, merged size and stretch with polynomial charges. |
| [PrimeInterval](GraphCounts/PrimeInterval.lean) | Prove a single prefix scan counts a prime interval, including reversed endpoints. |
| [BandCheck](GraphCounts/BandCheck.lean) | Charge the interval search predicate at every candidate pair in each coordinate. |
| [SetupProfile](GraphCounts/SetupProfile.lean) | Combine the measured setup charges with binary postprocessing. |
| [TestSyntax](GraphCounts/TestSyntax.lean) | Represent the fixed verifier tests by finite arithmetic expressions. |
| [RowSyntax](GraphCounts/RowSyntax.lean) | Compile prefix, matrix score and row inequalities into fixed tests. |
| [BlockSyntax](GraphCounts/BlockSyntax.lean) | Replace row-cardinality enumeration by a fixed power and compile the block tests. |
| [StaticTest](GraphCounts/StaticTest.lean) | Prove the compiled finite test equivalent to the complete static plan predicate. |
| [KeyBounds](GraphCounts/KeyBounds.lean) | Bound each input to the fixed test, allowing arbitrary fixed coordinates. |
| [PrefixStats](GraphCounts/PrefixStats.lean) | Compute prime-prefix counts and sums by a charged trial scan. |
| [TestProfile](GraphCounts/TestProfile.lean) | Bound compiled tests on all symmetric candidate boxes including prime statistics. |
| [SymmetryFee](GraphCounts/SymmetryFee.lean) | Charge the matrix symmetry check before installing each target. |
| [Screening](GraphCounts/Screening.lean) | Use the fixed test in the compiler and bound screening over every raw candidate. |
| [RowProduct](GraphCounts/RowProduct.lean) | Factor the product of all row encodings into prime interval products. |
| [IntervalProduct](GraphCounts/IntervalProduct.lean) | Bound intermediate products and fees for variable-length prime intervals. |
| [CorrectionCode](GraphCounts/CorrectionCode.lean) | Evaluate the common correction without enumerating row assignments. |
| [CorrectionProfile](GraphCounts/CorrectionProfile.lean) | Charge the correction once and preserve the emitted program. |
| [ShiftTrace](GraphCounts/ShiftTrace.lean) | Trace Euclidean remainders and the update of a single mark. |
| [PlanTrace](GraphCounts/PlanTrace.lean) | Compute sample coordinates with an explicit arithmetic trace. |
| [AddressTrace](GraphCounts/AddressTrace.lean) | Bound address calculations at leaves and offsets at internal calls. |
| [MarkCache](GraphCounts/MarkCache.lean) | Materialize shifted targets on the remaining coordinates and prove validity. |
| [PreparedJoint](GraphCounts/PreparedJoint.lean) | Build joint code with cached shifted targets and instrumented sample addresses. |
| [PreparedCost](GraphCounts/PreparedCost.lean) | Bound preparation arithmetic over a complete joint recursion tree. |
| [PreparedMerge](GraphCounts/PreparedMerge.lean) | Aggregate preparation fees over selected histogram cells. |
| [PreparedTargets](GraphCounts/PreparedTargets.lean) | Sum preparation fees over all accepted targets. |
| [PreparedProfile](GraphCounts/PreparedProfile.lean) | Include preparation over all selected cells in the binary decoder bound. |
| [LiteralExpr](GraphCounts/LiteralExpr.lean) | Split scalar charges exactly between constants and execution. |
| [MarkedFormula](GraphCounts/MarkedFormula.lean) | Expose the constant computations for marked digits and restoration. |
| [FinalFormula](GraphCounts/FinalFormula.lean) | Trace constants for digit extraction, normalization and the final divisor. |
| [SampleFormula](GraphCounts/SampleFormula.lean) | Trace factorial, binomial and power constants at weight leaves. |
| [NewtonFormula](GraphCounts/NewtonFormula.lean) | Generate and charge binomial coefficients in all Newton rows. |
| [KernelFormula](GraphCounts/KernelFormula.lean) | Charge literal generation for both interpolation kernels. |
| [JointFormula](GraphCounts/JointFormula.lean) | Combine cached preparation and literal generation in the same joint builder. |
| [MergeFormula](GraphCounts/MergeFormula.lean) | Include digit constants at every selected histogram cell. |
| [TargetFormula](GraphCounts/TargetFormula.lean) | Bound literal generation over all accepted targets. |
| [LengthTrace](GraphCounts/LengthTrace.lean) | Trace fixed parameter expressions and bound the final divisor. |
| [GeneratedProfile](GraphCounts/GeneratedProfile.lean) | Bound the combined generator counter and prove bit equality. |
| [GateCounts](GraphCounts/GateCounts.lean) | Count gates exactly under register operations and bound them by encoded space. |
| [RegisterPass](GraphCounts/RegisterPass.lean) | Instrument register traversals and derive the quadratic cost of retaining inputs. |
| [LinearKeep](GraphCounts/LinearKeep.lean) | Retain all input positions in a single pass with identical wiring. |
| [PairPass](GraphCounts/PairPass.lean) | Count visits for fanout and binary gates using linear retention. |
| [RegisterTree](GraphCounts/RegisterTree.lean) | Interpret composition trees and bound visits to code constructors. |
| [TreeRows](GraphCounts/TreeRows.lean) | Bound the size of expression trees and tabulated rows. |
| [TreeNewton](GraphCounts/TreeNewton.lean) | Bound the size of the Newton construction tree. |
| [TreeKernels](GraphCounts/TreeKernels.lean) | Relate composition nodes to arithmetic gates in each kernel. |
| [TreeJoint](GraphCounts/TreeJoint.lean) | Bound construction nodes independently of mark depth. |
| [TreeSum](GraphCounts/TreeSum.lean) | Bound construction nodes through both histogram sums and all targets. |
| [TreeProfile](GraphCounts/TreeProfile.lean) | Bound all code-constructor visits by a quadratic in emitted length. |
| [FlatCode](GraphCounts/FlatCode.lean) | Assign permanent register numbers and accumulate instructions in reverse order. |
| [FlatPair](GraphCounts/FlatPair.lean) | Compile shared inputs and arithmetic operations using permanent addresses. |
| [DirectTree](GraphCounts/DirectTree.lean) | Compile a composition tree in one pass and track the depth of operand lookups. |
| [DirectDepth](GraphCounts/DirectDepth.lean) | Bound every source path and the cumulative number of operand lookup steps. |
| [FlatStack](GraphCounts/FlatStack.lean) | Convert permanent numbers to offsets and recover the original stack program. |
| [DirectProfile](GraphCounts/DirectProfile.lean) | Bound source paths and tree visits in the direct compiler. |
| [LiteralBits](GraphCounts/LiteralBits.lean) | Trace conversion of arithmetic literals into little-endian bits. |
| [OperandTrace](GraphCounts/OperandTrace.lean) | Charge literal bits and stack address arithmetic. |
| [Rebuild](GraphCounts/Rebuild.lean) | Bound operand and counter arithmetic by the encoded stack size. |
| [PackInto](GraphCounts/PackInto.lean) | Serialize payloads into the output tail with one write per bit. |
| [FlatProfile](GraphCounts/FlatProfile.lean) | Include operand conversion and serialization in the direct compiler bound. |
| [KernelBuilder](GraphCounts/KernelBuilder.lean) | Produce interpolation trees and their static arithmetic fees together. |
| [JointBuilder](GraphCounts/JointBuilder.lean) | Share child computations between tree and fee projections. |
| [TargetBuilder](GraphCounts/TargetBuilder.lean) | Build charged trees for all selected cells and target sums. |
| [UnifiedBuilder](GraphCounts/UnifiedBuilder.lean) | Combine the charged tree builder and direct binary compiler. |
| [MeteredStack](GraphCounts/MeteredStack.lean) | Read the binary program and return the stack charge with its answer. |
| [WordOracle](GraphCounts/WordOracle.lean) | Collect binary prefix answers and compose generation with execution. |
| [WordReduction](GraphCounts/WordReduction.lean) | Fix a decoder before choosing an oracle or its polynomial cost bound. |
| [ChargedScan](GraphCounts/ChargedScan.lean) | Run each charged predicate once and preserve the order of survivors. |
| [ChargedCells](GraphCounts/ChargedCells.lean) | Include all raw histogram tests and list visits in the tree builder. |
| [FamilyExtras](GraphCounts/FamilyExtras.lean) | Bound all retained-family extras uniformly over target tests. |
| [ChargedTargets](GraphCounts/ChargedTargets.lean) | Fuse symmetry, target testing and charged family folds. |
| [Overhead](GraphCounts/Overhead.lean) | Integrate screening and setup counters into a single binary builder. |
| [IntegratedWords](GraphCounts/IntegratedWords.lean) | Prove polynomial integrated counters for unary counting and decision. |
| [BitStore](GraphCounts/BitStore.lean) | Read operands from a single packed bit string. |
| [SerialWork](GraphCounts/SerialWork.lean) | Bound round trips and new payload writes throughout stack execution. |
| [SerialStack](GraphCounts/SerialStack.lean) | Interpret the program with a contiguous store and prove equivalence. |
| [SerialPrefix](GraphCounts/SerialPrefix.lean) | Write prefix answers directly into the serialized store. |
| [SerialProfile](GraphCounts/SerialProfile.lean) | Bound serialized counting and decision with round-trip stack access. |
| [SerialChecks](GraphCounts/SerialChecks.lean) | Check the direct compiler, packed stack, interpolation and zero words. |
| [MultiStack](GraphCounts/MultiStack.lean) | Define simultaneous finite-stack transitions and prove the two-pass column identity. |
| [SweepRule](GraphCounts/SweepRule.lean) | Encode a two-sweep transition as a fixed finite single-tape rule. |
| [SweepOut](GraphCounts/SweepOut.lean) | Simulate simultaneous pushes on the outgoing tape sweep. |
| [SweepBack](GraphCounts/SweepBack.lean) | Turn at the unused column and simulate all pops on the return sweep. |
| [SweepTime](GraphCounts/SweepTime.lean) | Simulate t simultaneous transitions in t(2b+t+2) single-tape steps. |
| [StackInput](GraphCounts/StackInput.lean) | Initialize unary and certificate stacks directly from the injective tape codec. |
| [StackVerifier](GraphCounts/StackVerifier.lean) | Preserve the entire witness set and count under single-tape simulation. |
| [StackReduction](GraphCounts/StackReduction.lean) | Apply the graph reduction to polynomial-time finite-stack verifiers. |
| [TapeZipper](GraphCounts/TapeZipper.lean) | Represent a two-way tape by the finite lists on each side of its head. |
| [ManyTape](GraphCounts/ManyTape.lean) | Define simultaneous independent head motions on integer-indexed tapes. |
| [TapeActions](GraphCounts/TapeActions.lean) | Realize every multitape update with three rounds of stack commands. |
| [TapePhases](GraphCounts/TapePhases.lean) | Simulate a multitape run using finite control and two stacks per tape. |
| [ManyVerifier](GraphCounts/ManyVerifier.lean) | Preserve witnesses and compute the exact padded single-tape time bound. |
| [ManyReduction](GraphCounts/ManyReduction.lean) | Transfer the counting and decision reductions to fixed multitape verifiers. |
| [StackWhile](GraphCounts/StackWhile.lean) | Give structured stack programs an exact transition semantics. |
| [FinitePC](GraphCounts/FinitePC.lean) | Prove the continuation set is finite and closed under dispatch. |
| [WhileMachine](GraphCounts/WhileMachine.lean) | Compile structured stack programs to finite control with one final transition. |
| [SweepOutput](GraphCounts/SweepOutput.lean) | Preserve every output stack and restore the head to the origin. |
| [WhileTape](GraphCounts/WhileTape.lean) | Compile polynomial-time structured stack programs to fixed unary tape transducers. |
| [RipplePorts](GraphCounts/RipplePorts.lean) | Give Boolean stack operations for a single carry or borrow step. |
| [WhileRipple](GraphCounts/WhileRipple.lean) | Implement ripple addition and subtraction with exact dispatch counts. |
| [WhileTrim](GraphCounts/WhileTrim.lean) | Reverse and normalize the sum with an exact linear transition count. |
| [WhileMinus](GraphCounts/WhileMinus.lean) | Implement truncated subtraction with equal running times for both borrow outcomes. |
| [RowRipple](GraphCounts/RowRipple.lean) | Save unequal operands during a single ripple scan. |
| [RowReturn](GraphCounts/RowReturn.lean) | Restore the saved operand and commit or discard a trial result. |
| [RowRound](GraphCounts/RowRound.lean) | Execute one addition or trial subtraction with exact latency. |
| [RowBody](GraphCounts/RowBody.lean) | Link individual stack rows to the binary multiplication and division recurrences. |
| [RowLoop](GraphCounts/RowLoop.lean) | Bound the time for all multiplication or division rows by eight times the squared input width. |
| [WhileWiring](GraphCounts/WhileWiring.lean) | Inline a subprogram without changing its latency or touching unrelated stacks. |
| [WhileMove](GraphCounts/WhileMove.lean) | Move or normalize a binary word between two distinct stacks. |
| [RowInput](GraphCounts/RowInput.lean) | Normalize the divisor and handle zero before the main loop. |
| [RowOutput](GraphCounts/RowOutput.lean) | Select a result and clear every scratch stack in linear time. |
| [RowWide](GraphCounts/RowWide.lean) | Bound complete multiplication, quotient and remainder routines by twelve times squared width. |
| [StackArithmetic](GraphCounts/StackArithmetic.lean) | Implement the five arithmetic gates on nine Boolean stacks with at most twelve dispatches per unit of arithmetic charge. |
| [TapeArithmetic](GraphCounts/TapeArithmetic.lean) | Compile each operation to a single-tape transducer and bound the runtime by 195 times the fourth power of the input width. |
| [GateChecks](GraphCounts/GateChecks.lean) | Run arithmetic dispatches and inspect all nine stacks at the predicted final tick. |
| [WhileBound](GraphCounts/WhileBound.lean) | Compose upper bounds on structured stack executions. |
| [ReadVisit](GraphCounts/ReadVisit.lean) | Traverse a store entry while saving its exact encoded form. |
| [ReadPath](GraphCounts/ReadPath.lean) | Bound the size of a saved prefix including out-of-range reads. |
| [ReadSeek](GraphCounts/ReadSeek.lean) | Let the unary address bits drive the register lookup loop. |
| [ReadOperand](GraphCounts/ReadOperand.lean) | Decode either argument form and prove that the original store is restored exactly. |
| [WriteOperand](GraphCounts/WriteOperand.lean) | Write a self-delimiting result onto the serialized store with a linear dispatch count. |
| [InterpreterPorts](GraphCounts/InterpreterPorts.lean) | Share eleven Boolean stacks among the arithmetic bank, input program and serialized memory. |
| [InterpreterHeader](GraphCounts/InterpreterHeader.lean) | Decode three-bit operation tags and dispatch the corresponding arithmetic program. |
| [InterpreterLoop](GraphCounts/InterpreterLoop.lean) | Prove that a fixed stack interpreter evaluates every well-formed program. |
| [InterpreterTime](GraphCounts/InterpreterTime.lean) | Bound interpreter dispatches by twelve times the squared serial charge. |
| [InterpreterTape](GraphCounts/InterpreterTape.lean) | Use one fixed single-tape transducer for all programs and initial stores. |
| [TapePostprocess](GraphCounts/TapePostprocess.lean) | Prove polynomial single-tape postprocessing for every unary counting verifier given both input strings. |
| [StackPoly](GraphCounts/StackPoly.lean) | Combine independent unary computations with a common stack consumer. |
| [PostprocessCompose](GraphCounts/PostprocessCompose.lean) | Connect the two unary input producers to the fixed interpreter. |
| [StackDepth](GraphCounts/StackDepth.lean) | Bound all workspace depths and the output length by the input length plus elapsed dispatches. |
| [CallFan](GraphCounts/CallFan.lean) | Prepare a unary input on every designated stack and preserve the caller counter. |
| [CallClear](GraphCounts/CallClear.lean) | Capture the reversed output and clear the whole workspace in a single pass. |
| [StackCompose](GraphCounts/StackCompose.lean) | Substitute a polynomial unary input into a fixed stack subroutine. |
| [PrefixStep](GraphCounts/PrefixStep.lean) | Decrement the query index, call the routine and prepend its answer to the store. |
| [PrefixLoop](GraphCounts/PrefixLoop.lean) | Compute the entire serialized prefix in polynomial time by descending individual queries. |
| [UnaryProduct](GraphCounts/UnaryProduct.lean) | Multiply unary counters with exact nested-loop timing. |
| [PolynomialCounter](GraphCounts/PolynomialCounter.lean) | Evaluate every natural polynomial in unary and use its value as a subroutine input. |
| [StackHardness](GraphCounts/StackHardness.lean) | Reduce unary counting and decision to individual stack graph counts given a uniform program generator. |
| [HeadTape](GraphCounts/HeadTape.lean) | Represent a semi-infinite tape by two stacks and the scanned symbol. |
| [HeadPorts](GraphCounts/HeadPorts.lean) | Represent symbols and finite control by Boolean tracks and markers. |
| [HeadMotion](GraphCounts/HeadMotion.lean) | Simulate writing and moving with one simultaneous action, including the left boundary. |
| [HeadLoop](GraphCounts/HeadLoop.lean) | Simulate the transducer through its first halting state. |
| [HeadOutput](GraphCounts/HeadOutput.lean) | Recover the output word at head position zero, including trailing blank cells. |
| [TapeStackEquiv](GraphCounts/TapeStackEquiv.lean) | Prove equivalence of finite-stack and single-tape polynomial time for unary-to-binary functions. |
| [TapeHardness](GraphCounts/TapeHardness.lean) | State the conditional reduction for single-tape machines on both sides. |
| [WordFamily](GraphCounts/WordFamily.lean) | Allow a single finite program to use several unary parameters under one polynomial bound. |
| [FamilyCombine](GraphCounts/FamilyCombine.lean) | Compose multi-parameter programs and close them under concatenation and unary arithmetic. |
| [FamilyCopy](GraphCounts/FamilyCopy.lean) | Copy a bank of unequal-length words by two synchronized passes. |
| [FamilyCall](GraphCounts/FamilyCall.lean) | Execute one indexed subroutine while retaining its outer parameters and index. |
| [FamilyLoop](GraphCounts/FamilyLoop.lean) | Generate variable-length chunks in increasing order by a descending loop. |
| [FamilyFeed](GraphCounts/FamilyFeed.lean) | Substitute a computed word at a chosen input port without copying unrelated inputs. |
| [FamilyIndex](GraphCounts/FamilyIndex.lean) | Introduce a bounded loop index and split subprogram inputs into fixed and varying parameters. |
| [FamilyConcat](GraphCounts/FamilyConcat.lean) | Concatenate a bounded dependent family of words in polynomial time with the same outer parameters. |
| [FoldProgram](GraphCounts/FoldProgram.lean) | Compile a left fold using one accumulator register and bound its serialized evaluation cost. |
| [FamilyProgram](GraphCounts/FamilyProgram.lean) | Encode immediate arguments and run generated programs in a parameter context. |
| [FamilyFold](GraphCounts/FamilyFold.lean) | Compile and evaluate polynomial-length sequences of binary terms. |
| [FamilyArithmetic](GraphCounts/FamilyArithmetic.lean) | Generate arithmetic literals including factorials and powers with unary exponents. |
| [FamilySelect](GraphCounts/FamilySelect.lean) | Use threshold masks to expand a polynomially bounded binary value as a unary index. |
| [EmitTrace](GraphCounts/EmitTrace.lean) | Describe the exact bits emitted by composing register fragments. |
| [EmitRows](GraphCounts/EmitRows.lean) | Locate each forward difference in a contiguous range of registers. |
| [EmitLinear](GraphCounts/EmitLinear.lean) | Emit two instructions per linear term and locate the final subtraction. |
| [NewtonLayout](GraphCounts/NewtonLayout.lean) | Give closed register positions for both triangular passes of Newton interpolation. |
| [NewtonTrace](GraphCounts/NewtonTrace.lean) | Prove exact equality between the two triangular instruction streams and the recursive Newton compiler. |
| [FamilyRef](GraphCounts/FamilyRef.lean) | Generate depth-dependent register references in nested loops. |
| [FamilyLinear](GraphCounts/FamilyLinear.lean) | Generate linear terms, forward difference rows and back substitutions. |
| [FamilyNewton](GraphCounts/FamilyNewton.lean) | Generate the exact forward and backward triangular streams in polynomial time. |
| [UniformNewton](GraphCounts/UniformNewton.lean) | Construct the complete packed Newton program on a single tape for varying origin, degree and coefficient. |
| [FamilyTable](GraphCounts/FamilyTable.lean) | Serialize sample rows and evaluate compiled programs given polynomial work bounds. |
| [NewtonMachine](GraphCounts/NewtonMachine.lean) | Compute a selected coefficient end to end from uniformly generated binary samples. |
| [FamilySum](GraphCounts/FamilySum.lean) | Compute indexed sums, products and subroutine calls at variable unary arguments. |
| [LayerSamples](GraphCounts/LayerSamples.lean) | Extract a binomial coefficient of the normalized permutation sum from graph counts. |
| [LayerMachine](GraphCounts/LayerMachine.lean) | Compute prescribed cycle-count weights in uniform polynomial time given graph counting. |
| [MarkParameters](GraphCounts/MarkParameters.lean) | Construct a marked sampling plan and compute its scaling factors. |
| [RefineMachine](GraphCounts/RefineMachine.lean) | Compute a marked refinement from a uniform row of conditional weights. |
| [FamilyGCD](GraphCounts/FamilyGCD.lean) | Compute unary greatest common divisors by bounded threshold search. |
| [JointMachine](GraphCounts/JointMachine.lean) | Compile a fixed depth of marked refinements with input-dependent mark lengths. |
| [HistogramMachine](GraphCounts/HistogramMachine.lean) | Recover unweighted permutation counts for individual valid histogram cells. |
| [FamilyPredicate](GraphCounts/FamilyPredicate.lean) | Build uniform predicates by comparisons, Boolean operations and finite quantification. |
| [DedupMachine](GraphCounts/DedupMachine.lean) | Remove repeated marks even when collisions vary with the input. |
| [GuardMachine](GraphCounts/GuardMachine.lean) | Handle arbitrary histogram coordinates, including infeasible cells. |
| [BoundedTests](GraphCounts/BoundedTests.lean) | Count bounded witnesses and implement trial division and prime counts. |
| [FirstMachine](GraphCounts/FirstMachine.lean) | Find the first successful bounded candidate and generate prime tags. |
| [UniformPlan](GraphCounts/UniformPlan.lean) | Generate the prime labels, merged size and normalization for a fixed number of groups. |
| [TargetMachine](GraphCounts/TargetMachine.lean) | Check coverage, multiplicity and mixed-radix matrix constraints on a single tape. |
| [ColumnMachine](GraphCounts/ColumnMachine.lean) | Compile one histogram column and eliminate the sum over cycle counts. |
| [MergedColumns](GraphCounts/MergedColumns.lean) | Prove equality with the original merged decoder after eliminating the cycle loop. |
| [OrbitSweep](GraphCounts/OrbitSweep.lean) | Sum the orbit coordinate at fixed multiplicities and gcd sums. |
| [CoordinateScan](GraphCounts/CoordinateScan.lean) | Reduce the tuple family computation to uniform enumeration of coordinate tables. |
| [EnumerationReduction](GraphCounts/EnumerationReduction.lean) | Derive a single-tape reduction from uniform enumeration and verifier data. |
| [PaddedScan](GraphCounts/PaddedScan.lean) | Replace enumeration of passing indices by a bounded scan with zero on rejection. |
| [CoordinateCube](GraphCounts/CoordinateCube.lean) | Split a histogram table at a fresh key and prove exactness of the two loops. |
| [CubeMachine](GraphCounts/CubeMachine.lean) | Compile bounded coordinate sums, skipping duplicate keys at run time. |
| [UniformFamilies](GraphCounts/UniformFamilies.lean) | Compute the entire tuple contribution without an assumed histogram scan. |
| [FixedVectors](GraphCounts/FixedVectors.lean) | Uniform sums over fixed-length vectors with input-dependent entry bounds. |
| [TriangleBox](GraphCounts/TriangleBox.lean) | Use independent upper triangular entries for the symmetric target box. |
| [BoxMachine](GraphCounts/BoxMachine.lean) | Compile the entire target sum from the verifier filter and correction factor. |
| [BandArithmetic](GraphCounts/BandArithmetic.lean) | Bound unary dyadic parameters and check a pair of endpoints. |
| [BandMachine](GraphCounts/BandMachine.lean) | Implement the ordered search over prime interval endpoints. |
| [CorrectionMachine](GraphCounts/CorrectionMachine.lean) | Evaluate the full verifier correction from products over bounded prime intervals. |
| [RowMachine](GraphCounts/RowMachine.lean) | Compute prefix statistics, row constraints and matrix scores. |
| [SchemeMachine](GraphCounts/SchemeMachine.lean) | Compile all relation filters and the fixed verifier program. |
| [UniformReduction](GraphCounts/UniformReduction.lean) | Reduce witness counting for every verifier without a generator hypothesis. |
| [CountingHardness](GraphCounts/CountingHardness.lean) | Prove the single-tape implications and conditional lower bounds for unary source problems. |
| [OracleLayer](GraphCounts/OracleLayer.lean) | Uniform first-layer evaluation with a supplied table, including arbitrary answer values. |
| [AnswerLookup](GraphCounts/AnswerLookup.lean) | Implement sequential access to a self-delimiting graph-answer prefix with zero on overflow. |
| [PrefixContext](GraphCounts/PrefixContext.lean) | Supply precisely the prefix of answers required by the verifier. |
| [AnswerTape](GraphCounts/AnswerTape.lean) | Implement the postprocessor on two tracks of one tape with a fixed cell encoding. |
| [TruthTable](GraphCounts/TruthTable.lean) | Prove the uniform polynomial-time nonadaptive counting reduction. |
| [CheckWitness](GraphCounts/CheckWitness.lean) | Compile a bounded certificate test to a verifier preserving each witness. |
| [WitnessMatrix](GraphCounts/WitnessMatrix.lean) | Encode a graph and a preserving permutation by two Boolean matrices. |
| [WitnessValidity](GraphCounts/WitnessValidity.lean) | Characterize the valid matrices and count their encodings. |
| [CertificateRead](GraphCounts/CertificateRead.lean) | Read a certificate by sequential scans and quantify over vertices. |
| [PairMachine](GraphCounts/PairMachine.lean) | Verify a graph and a preserving permutation uniformly in polynomial time. |
| [CountingEquivalence](GraphCounts/CountingEquivalence.lean) | Prove both directions of the polynomial-time counting equivalence. |
| [ScaledComplete](GraphCounts/ScaledComplete.lean) | Prove truth-table completeness of the graph–automorphism pair count. |
| [Extract](GraphCounts/Extract.lean) |  |
| [ModularNewton](GraphCounts/ModularNewton.lean) | Interpolate in the binomial basis modulo any positive integer. |
| [OneBitLift](GraphCounts/OneBitLift.lean) | Lift coefficient residues using fresh orders for each bit. |
| [QuarticSchedule](GraphCounts/QuarticSchedule.lean) | Assign disjoint sample blocks and bound the coefficients. |
| [OrderBit](GraphCounts/OrderBit.lean) | Compute the probe position from the order and verify its bit. |
| [QuarticDecode](GraphCounts/QuarticDecode.lean) | Recover the graph count from one prescribed bit per scaled order. |
| [SlidingPascal](GraphCounts/SlidingPascal.lean) | Predict low bits by an alternating Pascal sum in natural arithmetic. |
| [SlidingRow](GraphCounts/SlidingRow.lean) | Prove that each history update consumes one new bit. |
| [SlidingEnd](GraphCounts/SlidingEnd.lean) | Recover full sample values on the last block for all large deficits. |
| [CarrySetup](GraphCounts/CarrySetup.lean) | Initialize the next loop iteration with a counter and a persistent word. |
| [CarryLoop](GraphCounts/CarryLoop.lean) | Charge every iteration for setup, execution and cleanup. |
| [CarryContext](GraphCounts/CarryContext.lean) | Compile polynomial iteration on a bounded word. |
| [BitHistory](GraphCounts/BitHistory.lean) | Bound the packed history and implement sequential lookups. |
| [SlidingMachine](GraphCounts/SlidingMachine.lean) | Implement the sliding decoder in bounded iteration. |
| [BitRecovery](GraphCounts/BitRecovery.lean) | Recover a graph count uniformly from the selected bits. |
| [ProbeMachine](GraphCounts/ProbeMachine.lean) | Compute bit positions and prove polynomial-time equivalence. |
| [BitTruthTable](GraphCounts/BitTruthTable.lean) | Prove a single-tape truth-table reduction to a fixed unary language. |
| [UnaryBitComplete](GraphCounts/UnaryBitComplete.lean) | Prove completeness of the fixed bit language for unary MP. |
| [TwoWords](GraphCounts/TwoWords.lean) | Feed two computed input words to a fixed program with explicit copying costs. |
| [WordScale](GraphCounts/WordScale.lean) | Measure and truncate words and build a unary exponential by bounded doubling. |
| [BinaryPadding](GraphCounts/BinaryPadding.lean) | Encode arbitrary binary inputs by unary lengths and account for both conversions. |
| [PaddedCertificate](GraphCounts/PaddedCertificate.lean) | Give a bijection preserving the count through zero extension of witnesses. |
| [ExponentialCollapse](GraphCounts/ExponentialCollapse.lean) | Prove the exponential counting and decision consequences in the finite-stack model. |
| [BinaryValue](GraphCounts/BinaryValue.lean) | Convert binary values and unary lengths with the canonical size bound. |
| [LiftCertificate](GraphCounts/LiftCertificate.lean) | Simulate a unary certificate test on any binary representation of the input. |
| [ExponentialEquivalence](GraphCounts/ExponentialEquivalence.lean) | Exhibit a single binary counting problem witnessing the converse. |
| [RankWitness](GraphCounts/RankWitness.lean) | Count fixed-width numerals below the deterministic output and prove both class equalities equivalent to fast graph counting. |
| [DecisionBits](GraphCounts/DecisionBits.lean) | Equate graph counting with decision of unary and exponential counting bits. |
| [SplitWitness](GraphCounts/SplitWitness.lean) | Read two certificate blocks and prove the product formula for their joint count. |
| [MiddleBit](GraphCounts/MiddleBit.lean) | Shift a specified bit to exactly half the certificate length. |
| [TaggedWitness](GraphCounts/TaggedWitness.lean) | Use a final tag to add counts on a common witness space. |
| [ThresholdDecision](GraphCounts/ThresholdDecision.lean) | Place existential and majority acceptance inside the middle-bit class. |
| [WordTracks](GraphCounts/WordTracks.lean) | Compile stack programs to a single head with an injective two-track input encoding. |
| [TrackLoad](GraphCounts/TrackLoad.lean) | Read unequal binary tracks and restore tape order. |
| [TrackRun](GraphCounts/TrackRun.lean) | Run the head simulation, return to the origin and extract the output. |
| [WordTapeEquiv](GraphCounts/WordTapeEquiv.lean) | Prove the converse simulation for words, decisions and certificate predicates. |
| [ExpTapeClock](GraphCounts/ExpTapeClock.lean) | Replace polynomial bounds in the exponential scale by explicit exponential clocks. |
| [ExactWitnessLength](GraphCounts/ExactWitnessLength.lean) | Normalize the witness length without changing the count. |
| [TapeDecisionClasses](GraphCounts/TapeDecisionClasses.lean) | Put the majority and middle-bit tests on one tape with fixed witness lengths. |
| [TapeCollapse](GraphCounts/TapeCollapse.lean) | State the hardness equivalences and implications entirely on single-tape machines. |
| [FrozenVerifier](GraphCounts/FrozenVerifier.lean) | Freeze the tape and head after halting without changing the final state. |
| [VerifierRun](GraphCounts/VerifierRun.lean) | Simulate arbitrary unary verifiers and read their final control state. |
| [UnaryReindex](GraphCounts/UnaryReindex.lean) | Prove closure under unary changes of index and pointwise binary transfer. |
| [EncodingTransfer](GraphCounts/EncodingTransfer.lean) | Transfer functions, languages and class equalities between unary and binary encodings. |
| [LayerValuation](GraphCounts/LayerValuation.lean) | Average fixed-edge estimates to bound the normalized exponent and prove coefficient divisibility. |
| [ShortLayer](GraphCounts/ShortLayer.lean) | Skip the common power of two and bound the quotient coefficients. |
| [ShortSchedule](GraphCounts/ShortSchedule.lean) | Place the shorter blocks at distinct, uniformly specified orders. |
| [ShortDecode](GraphCounts/ShortDecode.lean) | Recover all graph counts from the significant-bit schedule. |
| [ShortBudget](GraphCounts/ShortBudget.lean) | Compare the two sample counts by explicit polynomial and logarithmic bounds. |
| [ModularBacksolve](GraphCounts/ModularBacksolve.lean) | Use finite differences and descending substitution modulo the current modulus. |
| [BacksolveStore](GraphCounts/BacksolveStore.lean) | Serialize a partial row and bound the length at every stage. |
| [BacksolveMachine](GraphCounts/BacksolveMachine.lean) | Compile modular interpolation for any supplied row of samples. |
| [LiftMachine](GraphCounts/LiftMachine.lean) | Append the observed bit and reconstruct the next row of coefficient residues. |
| [ShortParameters](GraphCounts/ShortParameters.lean) | Compute the shorter block boundaries and the selector in polynomial time. |
| [ShortMachine](GraphCounts/ShortMachine.lean) | Recover the graph count from the shorter schedule with no small-layer table. |
| [ShortCompleteness](GraphCounts/ShortCompleteness.lean) | Generate the shorter prefix and prove unary MP completeness with the new selector. |
| [BinomialShift](GraphCounts/BinomialShift.lean) | Bound the power of two dividing a binomial coefficient and correct the carry in one observed bit. |
| [LayerQuotient](GraphCounts/LayerQuotient.lean) | Factor out the known roots and project the quotient residues back to exact coefficients. |
| [FactoredSchedule](GraphCounts/FactoredSchedule.lean) | Assign disjoint blocks with d evaluations per round at deficit d. |
| [FactoredBit](GraphCounts/FactoredBit.lean) | Locate each quotient bit using the valuation of the binomial factor. |
| [FactoredDecode](GraphCounts/FactoredDecode.lean) | Decode the prescribed bits of the scaled counts by modular interpolation. |
| [FactoredBudget](GraphCounts/FactoredBudget.lean) | Bound the sample count and the full prefix with leading term n⁴/8. |
| [FactoredParameters](GraphCounts/FactoredParameters.lean) | Compute query positions and sample indices uniformly on tape. |
| [FactoredLift](GraphCounts/FactoredLift.lean) | Prove the polynomial cost of residue lifting with carry correction. |
| [FactoredMachine](GraphCounts/FactoredMachine.lean) | Recover all layers and the graph count from the degree-reduced schedule. |
| [FactoredCompleteness](GraphCounts/FactoredCompleteness.lean) | Prove the single-tape truth-table reductions and unary MP completeness. |
| [TaperBounds](GraphCounts/TaperBounds.lean) | Use the actual support and pair factorial factors to bound each coefficient separately. |
| [TaperParity](GraphCounts/TaperParity.lean) | Align valuations so each new system is a Pascal matrix modulo two. |
| [TaperRow](GraphCounts/TaperRow.lean) | Verify the residue invariant and the transition that retires a completed column. |
| [TaperBudget](GraphCounts/TaperBudget.lean) | Bound the schedule that removes completed columns alone, with leading term n⁴/16. |
| [TaperSchedule](GraphCounts/TaperSchedule.lean) | Pack disjoint intervals of varying width and recover the bit selector from the order. |
| [TaperBit](GraphCounts/TaperBit.lean) | Prove that each observed bit and its predicted carry give the required parity equation. |
| [TaperDecode](GraphCounts/TaperDecode.lean) | Execute the nested interpolation loops and reconstruct the unscaled count. |
| [TaperParameters](GraphCounts/TaperParameters.lean) | Generate the shrinking intervals and prescribed positions on a single tape. |
| [TaperStore](GraphCounts/TaperStore.lean) | Pack variable-precision entries and implement a loop starting from a computed word. |
| [TaperPass](GraphCounts/TaperPass.lean) | Predict the stored part and append a bit to each remaining coefficient. |
| [TaperLoops](GraphCounts/TaperLoops.lean) | Bound the inner bit loop and outer support loop on tape. |
| [TaperMachine](GraphCounts/TaperMachine.lean) | Reconstruct the count in polynomial time from the prescribed answers. |
| [TaperCompleteness](GraphCounts/TaperCompleteness.lean) | Verify the truth-table reduction and unary MP completeness with shrinking widths. |
| [SwapFloor](GraphCounts/SwapFloor.lean) | Count forced transpositions and bound the common power of two at each support. |
| [SwapWindow](GraphCounts/SwapWindow.lean) | Prove that all columns beyond the active interval have zero next bit. |
| [SwapSavings](GraphCounts/SwapSavings.lean) | Sum the saved passes by columns and bound their total. |
| [SwapBudget](GraphCounts/SwapBudget.lean) | Prove the leading sample term n⁴/24 and a finite two-sided error bound. |
| [PascalParity](GraphCounts/PascalParity.lean) | Prove a triangular Pascal matrix identity modulo two at regularly spaced orders. |
| [WindowInformation](GraphCounts/WindowInformation.lean) | Count the possible coefficient tables under independent magnitude and divisibility constraints. |
| [TriangleSchedule](GraphCounts/TriangleSchedule.lean) | Choose distinct polynomially bounded orders by residue class. |
| [TriangleDecode](GraphCounts/TriangleDecode.lean) | Recover all admissible coefficients one bit at a time in increasing support order. |
| [TriangleOptimal](GraphCounts/TriangleOptimal.lean) | Match the exact information bound for the independent-column model. |
| [TriangleGraph](GraphCounts/TriangleGraph.lean) | Read the triangular observations from scaled graph counts and decode the graph sequence. |
| [TriangleBudget](GraphCounts/TriangleBudget.lean) | Compare the number of free bits with the count for consecutive samples. |
| [TriangleParameters](GraphCounts/TriangleParameters.lean) | Generate each triangular order and its prescribed bit position uniformly. |
| [TriangleRanks](GraphCounts/TriangleRanks.lean) | Prove that ticket numbers and physical probes correspond bijectively. |
| [TrianglePacking](GraphCounts/TrianglePacking.lean) | Compute both directions of the numbering and decode the dense answer word. |
| [TriangleState](GraphCounts/TriangleState.lean) | Store partial rows with one extra bit in columns already processed. |
| [TriangleLoops](GraphCounts/TriangleLoops.lean) | Verify the cost of both triangular reconstruction loops. |
| [TriangleMachine](GraphCounts/TriangleMachine.lean) | Recover the original graph count from the densely packed observations. |
| [TriangleCompleteness](GraphCounts/TriangleCompleteness.lean) | List only the required queries and prove unary MP completeness on a single tape. |
| [RemainderLoss](GraphCounts/RemainderLoss.lean) | Bound each gcd row by an affine function and charge the remainder of the mean. |
| [FirstBand](GraphCounts/FirstBand.lean) | Certify a smaller quartic leading coefficient from the first quotient interval. |
| [ActiveInterval](GraphCounts/ActiveInterval.lean) | Prove that live supports form an interval even after the remainder correction. |
| [SkewPlane](GraphCounts/SkewPlane.lean) | Interpolate staggered bit planes from consecutive orders. |
| [BoundaryPlanes](GraphCounts/BoundaryPlanes.lean) | Use triangular equations to join flat and staggered precision profiles. |
| [CompactBlock](GraphCounts/CompactBlock.lean) | Recover the entire rectangular range with one query per digit. |
| [CompactOrders](GraphCounts/CompactOrders.lean) | Prove that the consecutive and boundary probes occupy distinct addresses. |
| [CompactRuns](GraphCounts/CompactRuns.lean) | Partition the table at the endpoints of its columns. |
| [CompactSeparation](GraphCounts/CompactSeparation.lean) | Bound the space charged to each rectangle and separate their orders. |
| [CompactBudget](GraphCounts/CompactBudget.lean) | Keep all orders below the exact answer count plus a cubic logarithmic term. |
| [CompactOptimal](GraphCounts/CompactOptimal.lean) | Match the information bound with asymptotically dense orders. |
| [CompactGraph](GraphCounts/CompactGraph.lean) | Realize the probes with one prescribed bit of each scaled graph count. |
| [CompactPascal](GraphCounts/CompactPascal.lean) | Solve the equations on staggered planes using the known digits at entry. |
| [CompactLift](GraphCounts/CompactLift.lean) | Cache partial results while advancing the precision of each column. |
| [CompactSweep](GraphCounts/CompactSweep.lean) | Recover the complementary digits and finish the rectangle. |
| [CompactStages](GraphCounts/CompactStages.lean) | Execute the rectangles in order, passing residues between them. |
| [CompactDecode](GraphCounts/CompactDecode.lean) | Decode the exact graph number from the dense word of compact observations. |
| [LateHeights](GraphCounts/LateHeights.lean) | Estimate the separation between successive high column endpoints. |
| [WidthSupply](GraphCounts/WidthSupply.lean) | Prove that each small width persists for many consecutive rounds. |
| [FillGap](GraphCounts/FillGap.lean) | Split one residue adjustment into at most 200 available row widths. |
| [PairedEnds](GraphCounts/PairedEnds.lean) | Pair complementary boundary positions into full rows. |
| [GapPacking](GraphCounts/GapPacking.lean) | Allocate interior rounds to all prescribed boundary residues simultaneously. |
| [RoundStock](GraphCounts/RoundStock.lean) | Withdraw disjoint subsets of actual rows while preserving all outstanding width guarantees. |
| [RowLayout](GraphCounts/RowLayout.lean) | Combine row placements without shifting any earlier interval. |
| [LayerRows](GraphCounts/LayerRows.lean) | Allocate every constrained row of a large layer at its prescribed residue. |
| [LayerArea](GraphCounts/LayerArea.lean) | Match cells of the allocated rows bijectively with independent coefficient digits. |
| [Tiling](GraphCounts/Tiling.lean) | Show that the placement fills the whole interval of the required length. |
| [MixedRows](GraphCounts/MixedRows.lean) | Verify the staggered reconstruction under arbitrary admissible row placements. |
| [LayerReadout](GraphCounts/LayerReadout.lean) | Prove injectivity for both the initial compact layout and the eventual tilings. |
| [DenseStart](GraphCounts/DenseStart.lean) | Advance the first order of each large layer by exactly its number of replies. |
| [DenseOrders](GraphCounts/DenseOrders.lean) | Combine all layers into one placement with a fixed finite set of unused orders. |
| [DenseSelector](GraphCounts/DenseSelector.lean) | Prove bijectivity for independent tables and extract the graph word using a single selector. |
| [DenseRecovery](GraphCounts/DenseRecovery.lean) | Recover exact graph counts and identify the last queried order beyond the cutoff. |
| [PrimeProjection](GraphCounts/PrimeProjection.lean) | Project each cycle onto its least prime divisor and keep the forced parity term. |
| [PrimeDual](GraphCounts/PrimeDual.lean) | Derive divisibility of actual coefficients from integer dual witnesses. |
| [GcdGram](GraphCounts/GcdGram.lean) | Expand the gcd matrix into totient-weighted squares and support it at a cycle list. |
| [TwoPoint](GraphCounts/TwoPoint.lean) | Reduce a linear functional under one moment constraint to one or two points. |
| [PairCeiling](GraphCounts/PairCeiling.lean) | Certify a strict bound on twice the orbit count by finitely many pairs, including parity. |
| [ExtremalWindow](GraphCounts/ExtremalWindow.lean) | Transfer both certificates to a window for the reduced Burnside coefficient. |
| [MaskedDecode](GraphCounts/MaskedDecode.lean) | Skip arbitrary known digits in an executable triangular decoder. |
| [CertifiedRecovery](GraphCounts/CertifiedRecovery.lean) | Recover the exact graph count from the remaining orders with certified windows. |
| [FamilyShapes](GraphCounts/FamilyShapes.lean) | Express family cardinalities through cycle partitions and sum vertex marks. |
| [MarkedPart](GraphCounts/MarkedPart.lean) | Remove the marked part and transport the centralizer factors. |
| [FamilyRecurrence](GraphCounts/FamilyRecurrence.lean) | Derive the associated Stirling recurrence including empty cases. |
| [DerangementRows](GraphCounts/DerangementRows.lean) | Compute family cardinalities with two arrays. |
| [PairAlgorithm](GraphCounts/PairAlgorithm.lean) | Compute a parity-corrected upper bound by enumerating straddling pairs. |
| [DualAlgorithm](GraphCounts/DualAlgorithm.lean) | Round dual candidates to integer weights and extract certified trailing zeros. |
| [PrimeSearch](GraphCounts/PrimeSearch.lean) | Maximize the certified lower bound over prime prefixes. |
| [ExtremalAlgorithm](GraphCounts/ExtremalAlgorithm.lean) | Generate and cache both endpoints and recover the exact graph count. |
| [ExtremalTickets](GraphCounts/ExtremalTickets.lean) | Prove the exact query count, distinct orders and comparison with the original triangular budget. |
| [ExtremalOptimal](GraphCounts/ExtremalOptimal.lean) | Prove matching upper and lower bounds for arbitrary independent columns inside the computed windows. |
| [ExcessLoss](GraphCounts/ExcessLoss.lean) | Quantify the exponent loss away from cycle lengths two and four. |
| [ExcessTail](GraphCounts/ExcessTail.lean) | Bound the residual coefficient and the size of high-exponent descriptions. |
| [ExcessMenu](GraphCounts/ExcessMenu.lean) | Generate exactly the sorted lists within the prescribed excess budget. |
| [OffsetDecode](GraphCounts/OffsetDecode.lean) | Infer high digits with their carries from a known offset and a low residue. |
| [HighTerms](GraphCounts/HighTerms.lean) | Sum the short descriptions with the correct permutation multiplicities. |
| [OffsetAlgorithm](GraphCounts/OffsetAlgorithm.lean) | Precompute the offsets and decode from the smaller prescribed set of graph observations. |
| [ExcessFloor](GraphCounts/ExcessFloor.lean) | Bound the minimum exponent away from the two and three cycle lengths. |
| [LowTerms](GraphCounts/LowTerms.lean) | Determine the low residue from the same restricted family of cycle lists. |
| [TwoSided](GraphCounts/TwoSided.lean) | Precompute both ends and recover the graph count from just the middle interval. |
| [SparseKernel](GraphCounts/SparseKernel.lean) | Prove that the updated generators span exactly the kernel of the selected row. |
| [SparseHalving](GraphCounts/SparseHalving.lean) | Split the old group into two equal cosets and maintain its representative. |
| [SparseDigit](GraphCounts/SparseDigit.lean) | Decide the coset from one observed bit even with a known additive offset. |
| [SparseSearch](GraphCounts/SparseSearch.lean) | Search for the first informative digit and generator. |
| [SparsePivot](GraphCounts/SparsePivot.lean) | Certify the pivot and justify skipping a row when the search fails. |
| [SparseRow](GraphCounts/SparseRow.lean) | Account for one observation and prove that the next subgroup gains precision on the row. |
| [SparseScan](GraphCounts/SparseScan.lean) | Separate the request schedule from the answers and propagate the invariant across a block. |
| [SparsePascal](GraphCounts/SparsePascal.lean) | Use modular Newton inversion to detect every coefficient at consecutive arguments. |
| [SparseStrip](GraphCounts/SparseStrip.lean) | Recover a strip in at most t(D+1) positions with at most one request per position. |
| [SparseDiagonal](GraphCounts/SparseDiagonal.lean) | Identify the initial group from the known low residues of each coefficient. |
| [SparseCount](GraphCounts/SparseCount.lean) | Prove the exact number of requested bits for arbitrary starting precisions. |
| [SparseCarry](GraphCounts/SparseCarry.lean) | Transport natural number samples to the strip, including the carry from all lower digits. |
| [SparseRecover](GraphCounts/SparseRecover.lean) | Read one prescribed bit of the scaled graph count per selected order to recover a sparse strip. |
| [SparseImage](GraphCounts/SparseImage.lean) | Count a subgroup using its image and kernel, then bound the index by doubling the image. |
| [SparseRank](GraphCounts/SparseRank.lean) | Show that k cyclic outputs can reveal at most k independent parity constraints. |
| [SparseDepth](GraphCounts/SparseDepth.lean) | Filter difference vectors by the divisibility of all coordinates. |
| [SparseBlockRank](GraphCounts/SparseBlockRank.lean) | Count the slow directions detectable by the rows of a consecutive block. |
| [SparseDrop](GraphCounts/SparseDrop.lean) | Prove that one successful read decreases exactly one rank in the filtration. |
| [SparsePotential](GraphCounts/SparsePotential.lean) | Sum the cumulative rank inequalities with geometric weights. |
| [SparseRecurrence](GraphCounts/SparseRecurrence.lean) | Prove the potential recurrence for the actual schedule given a precision bound on the inverse. |
| [SparseSlow](GraphCounts/SparseSlow.lean) | Bound the potential below using any direction still missing a specified precision. |
| [SparseDecay](GraphCounts/SparseDecay.lean) | Iterate the contraction and turn it into a finite stopping criterion. |
| [SparseRectangle](GraphCounts/SparseRectangle.lean) | Apply the criterion to a rectangle and prove its exact number of observations. |
| [SparseNewton](GraphCounts/SparseNewton.lean) | Prove integral Newton interpolation with a common factor on the first samples. |
| [SparseRun](GraphCounts/SparseRun.lean) | Evaluate the polynomial of a consecutive run of roots by a falling or rising factorial. |
| [SparseLoss](GraphCounts/SparseLoss.lean) | Bound the precision loss of each binomial factor in a product. |
| [SparseIsolate](GraphCounts/SparseIsolate.lean) | Use a product of consecutive root runs to isolate a single coefficient. |
| [SparseMoments](GraphCounts/SparseMoments.lean) | Invert the weighted binomial moments with a given cover of the other degrees. |
| [SparseRuns](GraphCounts/SparseRuns.lean) | Decompose finite sets of degrees into consecutive intervals and bound the effect of deletion. |
| [SparseInverse](GraphCounts/SparseInverse.lean) | Prove the precision bound and rectangle stopping test for arbitrary nonempty degree sets. |
| [SparseLog](GraphCounts/SparseLog.lean) | Lower-bound the logarithm of the contraction factor by a quadratic. |
| [SparseCutoff](GraphCounts/SparseCutoff.lean) | Select the exponential weight and eliminate it from the stopping criterion. |
| [SparseBound](GraphCounts/SparseBound.lean) | Prove the explicit square-root bound for the final position and decode all coefficients. |
| [SparseGraph](GraphCounts/SparseGraph.lean) | Count selected positions, rule out all later reads and recover a rectangle from graph bits. |
| [SparseFrame](GraphCounts/SparseFrame.lean) | Carry residues across endpoint changes, restoring completed columns with the known offset. |
| [SparseSlots](GraphCounts/SparseSlots.lean) | Compute the last actual read and bound it by the real-valued estimate. |
| [SparsePlan](GraphCounts/SparsePlan.lean) | Join disjoint plans and read the specified graph digit on each band. |
| [SparseBand](GraphCounts/SparseBand.lean) | Update all columns and add exactly the demand of the new rectangle. |
| [SparseLayout](GraphCounts/SparseLayout.lean) | Build an ordered list of constant-support bands from all endpoints. |
| [SparseLayer](GraphCounts/SparseLayer.lean) | Prove the exact number of reads and reconstruction for an entire deficit layer. |
| [SparseEndpoints](GraphCounts/SparseEndpoints.lean) | Generate the windows and their offsets from the cycle data and bound the height. |
| [SparseOrders](GraphCounts/SparseOrders.lean) | Chain layers at the next safe order and prove the isolation inequalities. |
| [SparsePrefix](GraphCounts/SparsePrefix.lean) | Prove that the selected digit of each order is independent of the target. |
| [SparseTotal](GraphCounts/SparseTotal.lean) | Prove exact graph count recovery from exactly the free middle bits. |
| [SparseCache](GraphCounts/SparseCache.lean) | Store the generator matrix and representative as vectors, using one pivot search per row. |
| [SparseCachedBand](GraphCounts/SparseCachedBand.lean) | Materialize all requests of a band and bypass empty degree sets. |
| [SparseCachedLayout](GraphCounts/SparseCachedLayout.lean) | Share the plan and data of completed bands and layers. |
| [SparseExecutable](GraphCounts/SparseExecutable.lean) | Prove the executable schedule and decoder equal to the specifications. |
| [SparseVariation](GraphCounts/SparseVariation.lean) | Charge horizontal run starts to adjacent endpoint changes. |
| [SparseMarks](GraphCounts/SparseMarks.lean) | Bound the number of bands by the number of endpoint marks. |
| [SparseCharge](GraphCounts/SparseCharge.lean) | Convert the logarithmic square-root term to a linear bound with a free parameter. |
| [SparseBudget](GraphCounts/SparseBudget.lean) | Charge each rectangle against its endpoint and variation allowances. |
| [SparseAmortized](GraphCounts/SparseAmortized.lean) | Sum the position bound through an entire layout. |
| [SparseOverhead](GraphCounts/SparseOverhead.lean) | Bound the last scheduled order after all isolation gaps. |
| [SparseEnvelope](GraphCounts/SparseEnvelope.lean) | Derive a uniform order bound from a bound on endpoint variation. |
| [ExcessBulk](GraphCounts/ExcessBulk.lean) | Sum all admitted cycle types once and prove when the subtotal equals the whole coefficient. |
| [BulkWindow](GraphCounts/BulkWindow.lean) | Use the same subtotal for the lower residue and upper offset, closing complete columns. |
| [BulkDecoder](GraphCounts/BulkDecoder.lean) | Recover graph counts from the shared subtotal and prove the criterion for zero queries. |
| [BulkFactor](GraphCounts/BulkFactor.lean) | Prove factorial and energy identities for a batch of equal cycles. |
| [BulkTransport](GraphCounts/BulkTransport.lean) | Remove one allowed length and update the excess and all remaining gcd sums. |
| [BulkRecurrence](GraphCounts/BulkRecurrence.lean) | Prove the exact state recurrence and sufficient conditions for merging states. |
| [BulkCorrespondence](GraphCounts/BulkCorrespondence.lean) | Match admissible multisets bijectively with sorted cycle lists. |
| [BulkMemo](GraphCounts/BulkMemo.lean) | Prove cache and summation invariants for the dynamic program. |
| [BulkCached](GraphCounts/BulkCached.lean) | Verify the memoized recursion and its final division. |
| [BulkExecutable](GraphCounts/BulkExecutable.lean) | Run the cached recursion in prime-factor order and recover the graph count. |
| [BulkDirect](GraphCounts/BulkDirect.lean) | Compute exact graph counts directly with a cache shared across all deficit layers. |
| [OrderShapes](GraphCounts/OrderShapes.lean) | Split cycle partitions by the multiplicity of a selected length, including fixed points. |
| [OrderTransfer](GraphCounts/OrderTransfer.lean) | Transport permutation weights and sum over all cycle counts at once. |
| [OrderPrune](GraphCounts/OrderPrune.lean) | Discard gcd sums for lengths exceeding the remaining size. |
| [OrderCache](GraphCounts/OrderCache.lean) | Verify a cache of suffix values at a fixed modulus, with zero for exact arithmetic. |
| [OrderCount](GraphCounts/OrderCount.lean) | Compute exact graph counts and residues at any positive modulus without modular division. |
| [PrimeWords](GraphCounts/PrimeWords.lean) | Cancel the first differing prime after the common prefix. |
| [PrimeCut](GraphCounts/PrimeCut.lean) | Reconstruct gcd sums by recursing on tied leading primes. |
| [PrimeBins](GraphCounts/PrimeBins.lean) | Bound the supports and multiplicities of the tail products. |
| [PrimeSketch](GraphCounts/PrimeSketch.lean) | Prove that two histograms per depth determine all suffix evaluations. |
| [PrimeLarge](GraphCounts/PrimeLarge.lean) | Store lengths above the cutoff in a bounded number of slots. |
| [PrimeWidth](GraphCounts/PrimeWidth.lean) | Give an explicit finite bound on distinct future gcd vectors. |
| [PrimeOrder](GraphCounts/PrimeOrder.lean) | Relate every cut of the implemented sort to its prime-word boundary. |
| [PrimeSchedule](GraphCounts/PrimeSchedule.lean) | Bound the distinct suffix vectors including the four small lengths. |
| [PrimeStates](GraphCounts/PrimeStates.lean) | Bound the number of states with remaining size and clipped gcd sums. |
| [OrderReach](GraphCounts/OrderReach.lean) | Every stored key has a history supported on the processed prefix. |
| [OrderMemory](GraphCounts/OrderMemory.lean) | A uniform bound on the actual hash map size, including the final stage. |
| [OrderCharge](GraphCounts/OrderCharge.lean) | An exact weighted count of expansions through all sibling calls. |
| [OrderWork](GraphCounts/OrderWork.lean) | The exact expansion count and a finite bound on recursive calls. |
| [PrimeDeep](GraphCounts/PrimeDeep.lean) | After the first match every index t satisfies t times the square of its largest prime factor at most X. |
| [PrimeRepeat](GraphCounts/PrimeRepeat.lean) | A correction for repeated leading primes allows one shared first histogram. |
| [PrimeCompact](GraphCounts/PrimeCompact.lean) | A compact description of all future gcd sums. |
| [PrimeSavings](GraphCounts/PrimeSavings.lean) | Bounds on actual keys and calls using a single full histogram. |
| [PrimeLift](GraphCounts/PrimeLift.lean) | A finite comparison of deep and ordinary index sets through prime multiplication. |
| [OrderClosure](GraphCounts/OrderClosure.lean) | All children of a completed key are present, except terminal calls. |
| [OrderComplete](GraphCounts/OrderComplete.lean) | The cache consists of exactly the reachable keys, independently of the modulus. |
| [PrimeSeparate](GraphCounts/PrimeSeparate.lean) | The gcd sums on the joint support distinguish two multisets of positive integers. |
| [PrimeThreshold](GraphCounts/PrimeThreshold.lean) | At a prime boundary the smaller prime factors remain available for queries. |
| [PrimeWitness](GraphCounts/PrimeWitness.lean) | The reserved weight prevents clipping from identifying two smooth partitions. |
| [PrimeLower](GraphCounts/PrimeLower.lean) | A lower bound for the actual cache size and call count at every prime at least five. |
| [PrimeProject](GraphCounts/PrimeProject.lean) | Discarding primes above the cut preserves the interaction and respects the weight budget. |
| [PrimeProfile](GraphCounts/PrimeProfile.lean) | A single smooth partition and the smaller tables determine the suffix answers. |
| [PrimeUpper](GraphCounts/PrimeUpper.lean) | Finite upper bounds for the executable cache and calls in terms of smooth partitions. |
| [PrimeMaximum](GraphCounts/PrimeMaximum.lean) | Removing the largest part leaves a visible partition, at a cost of at most n+1. |
| [PrimeSquare](GraphCounts/PrimeSquare.lean) | Encode square-weighted exceptional parts using the deep histogram. |
| [PrimeException](GraphCounts/PrimeException.lean) | Split a smooth partition into its strict and repeated-prime parts. |
| [PrimeSandwich](GraphCounts/PrimeSandwich.lean) | A common partition count controls both sides of the cache and call estimates. |
| [PrimeCube](GraphCounts/PrimeCube.lean) | Every subset of the first k positive integers gives a key once n is at least the cube of k+1. |
| [PrimeGrowth](GraphCounts/PrimeGrowth.lean) | The traversal exceeds every polynomial call bound, for any choice of modulus. |
| [PrimeDivisors](GraphCounts/PrimeDivisors.lean) | Control the large square divisors and the integers with many divisors by a dyadic sum. |
| [PrimeThin](GraphCounts/PrimeThin.lean) | An elementary sparse upper bound for the tail indices. |
| [PrimeBitBound](GraphCounts/PrimeBitBound.lean) | Convert estimates for the two types of records to an explicit power of two. |
| [PrimeSubexp](GraphCounts/PrimeSubexp.lean) | A uniform finite bound for keys and calls in terms of the input bit length. |
| [PrimeAsymptotic](GraphCounts/PrimeAsymptotic.lean) | The logarithms of both counts are little-o of square root n divided by any fixed power of log n. |
| [PrimeHarmonic](GraphCounts/PrimeHarmonic.lean) | Dyadic prime counts give an integer reciprocal sum bound. |
| [PrimeMoments](GraphCounts/PrimeMoments.lean) | Repeated marking of a prime divisor gives a factorial saving. |
| [PrimeStrata](GraphCounts/PrimeStrata.lean) | Group the admissible indices by the bit length of their largest prime factor. |
| [PrimeCertificate](GraphCounts/PrimeCertificate.lean) | An explicit certificate checks all bit lengths by factorial inequalities. |
| [PrimeUniform](GraphCounts/PrimeUniform.lean) | One uniform parameter supplies the whole certificate. |
| [PrimeTuned](GraphCounts/PrimeTuned.lean) | An automatic finite bound for the executable cache and calls, including small inputs. |
| [PrimeBand](GraphCounts/PrimeBand.lean) | A lower bound on the number of primes in dyadic bands. |
| [PrimeBalance](GraphCounts/PrimeBalance.lean) | Reflect pairs of equally weighted label vectors to fix the total bit budget. |
| [PrimeProducts](GraphCounts/PrimeProducts.lean) | Count collisions of ordered products, allowing repeated primes. |
| [PrimeFamily](GraphCounts/PrimeFamily.lean) | Construct a large set of smooth products in a fixed interval of bit lengths. |
| [PrimePacking](GraphCounts/PrimePacking.lean) | Check abundance and total weight to obtain a doubly exponential lower certificate. |
| [PrimeLowerPlan](GraphCounts/PrimeLowerPlan.lean) | Generate and check a lower certificate from the input bit length, paired with the upper estimate. |
| [PrimeNewton](GraphCounts/PrimeNewton.lean) | Finite triangular expansion of q raised to xy over the rationals. |
| [PrimeKernel](GraphCounts/PrimeKernel.lean) | A sum of squares for products of the one-dimensional kernels. |
| [PrimeStrict](GraphCounts/PrimeStrict.lean) | Strict positivity from a maximal point in the support. |
| [PrimeGram](GraphCounts/PrimeGram.lean) | Apply the kernel to divisor multiplicities using the totient identity. |
| [PrimeTensor](GraphCounts/PrimeTensor.lean) | Padded columns and the energy, weight and centralizer factors. |
| [PrimeMinor](GraphCounts/PrimeMinor.lean) | Independence of the rows of the padded rational submatrix. |
| [PrimeRank](GraphCounts/PrimeRank.lean) | Full rank of the minor and monotonicity under restriction. |
| [PrimeRankLower](GraphCounts/PrimeRankLower.lean) | Embed the minor in an actual cut at a prime threshold. |
| [PrimeResidual](GraphCounts/PrimeResidual.lean) | Read all live gcd coordinates from a cached state and factor each tensor entry. |
| [PrimeRankUpper](GraphCounts/PrimeRankUpper.lean) | Factor each rational flattening through its own slice of the cache. |
| [PrimeRankSum](GraphCounts/PrimeRankSum.lean) | Bound the sum of ranks at nonempty suffixes by the actual cache size. |
| [PrimeRankBridge](GraphCounts/PrimeRankBridge.lean) | Compare maximal rank, sum of ranks and cache size through the same smooth partition count. |
| [PrimePair](GraphCounts/PrimePair.lean) | Coprime scaling on opposite sides of an arbitrary cut with blockwise padding. |
| [PrimePairRank](GraphCounts/PrimePairRank.lean) | Rank contributed by paired families of multisets on the two sides. |
| [PrimePairPack](GraphCounts/PrimePairPack.lean) | Use every subset of the alphabet, with fixed points on either side. |
| [PrimeGrid](GraphCounts/PrimeGrid.lean) | Injective prime products and paths changing one coordinate at a time. |
| [PrimeGridFiber](GraphCounts/PrimeGridFiber.lean) | A complementary tuple and an old coordinate identify a fiber of paired products. |
| [PrimeGridCut](GraphCounts/PrimeGridCut.lean) | Bound rank at any bipartition separating two large sets of grid vertices. |
| [PrimeAnyOrder](GraphCounts/PrimeAnyOrder.lean) | Every order of the cycle lengths admits a balanced cut. |
| [PrimeGridBand](GraphCounts/PrimeGridBand.lean) | Dyadic prime density via the central binomial coefficient. |
| [PrimeGridSize](GraphCounts/PrimeGridSize.lean) | Volume, total axis size and largest product of a dyadic prime grid. |
| [PrimeGridLimit](GraphCounts/PrimeGridLimit.lean) | Uniform rank lower bound over all orders from explicit grid parameters. |
| [PrimeGridPlan](GraphCounts/PrimeGridPlan.lean) | Compute an all-orders rank certificate from the bit length. |
| [PrimeGridError](GraphCounts/PrimeGridError.lean) | Estimate the density loss and the fixed threshold for the certificate. |
| [PrimeGridSharp](GraphCounts/PrimeGridSharp.lean) | Prove totality for large inputs and the double-logarithmic lower estimate for every order. |
| [PrimeTree](GraphCounts/PrimeTree.lean) | A binary tree of rational bilinear maps and the linear context above any subtree. |
| [PrimeTreeRank](GraphCounts/PrimeTreeRank.lean) | Factor each flattening through the outgoing wire of its subtree. |
| [PrimeTreePromise](GraphCounts/PrimeTreePromise.lean) | Recover zero entries by adding a left weight tag when only valid partitions are specified. |
| [PrimeTreeCut](GraphCounts/PrimeTreeCut.lean) | Find a balanced subtree for any shape and apply the grid obstruction. |
| [PrimeTreeSharp](GraphCounts/PrimeTreeSharp.lean) | Width lower bounds for all read-once binary contraction trees, including the promise version. |
| [PrimeEuler](GraphCounts/PrimeEuler.lean) | Bound a multiplicative moment of distinct prime factors by a finite Euler product. |
| [PrimeTilt](GraphCounts/PrimeTilt.lean) | Round each prime up to a power of two on a chosen scale. |
| [PrimeWindows](GraphCounts/PrimeWindows.lean) | Sum the weighted prime reciprocals across equal bit intervals. |
| [PrimeWindowCost](GraphCounts/PrimeWindowCost.lean) | Use the squarefree part and convert the weighted moment to an integer count. |
| [PrimeWindowCover](GraphCounts/PrimeWindowCover.lean) | Cover every index by a small value, a large square divisor or a high moment. |
| [PrimeWindowBound](GraphCounts/PrimeWindowBound.lean) | Derive a finite cache and call bound from a single square inequality. |
| [PrimeWindowTune](GraphCounts/PrimeWindowTune.lean) | Choose the number of prime intervals from the scale of the lower bound. |
| [PrimeWindowSharp](GraphCounts/PrimeWindowSharp.lean) | Recover the second correction in the double logarithm of the call bound. |
| [PrimeOptimal](GraphCounts/PrimeOptimal.lean) | Bound the minimum rank over orders and actual recursive calls on the same finite scale. |
| [PrimePathRatio](GraphCounts/PrimePathRatio.lean) | A factorial shift bound on the multiplicity of the possible signs of a path. |
| [PrimePathCount](GraphCounts/PrimePathCount.lean) | Encode endpoint pairs by completed prefix sets and bound the reconstruction factor. |
| [PrimeShortPad](GraphCounts/PrimeShortPad.lean) | Two of the first three cycle lengths allow constant-cardinality padding. |
| [PrimeBlockRank](GraphCounts/PrimeBlockRank.lean) | A rank criterion for weight blocks with arbitrary left and right lists. |
| [PrimeCrossing](GraphCounts/PrimeCrossing.lean) | Gcd-preserving pairs of alphabets with independent changes of prime. |
| [PrimeCrossRank](GraphCounts/PrimeCrossRank.lean) | Full rank for a family of multisets under the paired weight budget. |
| [PrimePalette](GraphCounts/PrimePalette.lean) | Bound the fraction of colorings that keep the residual primes grey. |
| [PrimePaint](GraphCounts/PrimePaint.lean) | Extract a subfamily with compatible colors by averaging. |
| [PrimeExtract](GraphCounts/PrimeExtract.lean) | Turn crossings with varying prime multipliers into a full-rank minor. |
| [PrimeTraffic](GraphCounts/PrimeTraffic.lean) | Convert bounded weighted path occupancy into a lower bound on rational rank. |
| [PrimeGap](GraphCounts/PrimeGap.lean) | Lower bound for the squared divisor distance between histograms. |
| [PrimeDominance](GraphCounts/PrimeDominance.lean) | Rational row scaling and a strict diagonal dominance criterion. |
| [PrimeDistortion](GraphCounts/PrimeDistortion.lean) | Full rank with independent multiplicative errors on entries. |
| [PrimeNearPair](GraphCounts/PrimeNearPair.lean) | Apply the distance estimate to a minor with paired cycle lengths. |
| [PrimeNearGrid](GraphCounts/PrimeNearGrid.lean) | Count prime grid crossings for approximate cut matrices. |
| [PrimePhiVolume](GraphCounts/PrimePhiVolume.lean) | Bound each residual totient from below by the size of the residual grid. |
| [PrimeNearTree](GraphCounts/PrimeNearTree.lean) | Recover the zeros outside weight n with an extra weight index. |
| [PrimeRobust](GraphCounts/PrimeRobust.lean) | Exponential width even with exponential pointwise distortion on valid partitions. |
| [PrimeCodeBall](GraphCounts/PrimeCodeBall.lean) | A binomial upper bound on the volume of a Hamming ball. |
| [PrimeCodePack](GraphCounts/PrimeCodePack.lean) | A maximal separated family covers the full Boolean cube. |
| [PrimeCodeParity](GraphCounts/PrimeCodeParity.lean) | Parity of divisor counts is a bijective encoding on any positive alphabet. |
| [PrimeCodeGap](GraphCounts/PrimeCodeGap.lean) | Accumulate the squared distance over all parity mismatches. |
| [PrimeCodeMinor](GraphCounts/PrimeCodeMinor.lean) | Use a separated code to withstand larger errors in a paired minor. |
| [PrimeLargeError](GraphCounts/PrimeLargeError.lean) | Use the actual lower endpoints of prime intervals in the separation bound. |
| [PrimeErrorScale](GraphCounts/PrimeErrorScale.lean) | A simultaneous bound on pointwise approximation error and required tree width. |
| [PrimeQuantize](GraphCounts/PrimeQuantize.lean) | An exact totient budget and the rounded vector of divisor counts. |
| [PrimeAffine](GraphCounts/PrimeAffine.lean) | Integer tangent slopes for the orbit exponent. |
| [PrimeAffineSum](GraphCounts/PrimeAffineSum.lean) | Bound the multiplicative error of the full sum of tangents. |
| [PrimeAffineProduct](GraphCounts/PrimeAffineProduct.lean) | A nonnegative rational product formula with an explicit error certificate. |
| [PrimePhiMass](GraphCounts/PrimePhiMass.lean) | Euler product estimate for the squared inverse totient ratio. |
| [PrimePhiAverage](GraphCounts/PrimePhiAverage.lean) | A uniform mean square bound for the inverse totient ratio. |
| [PrimeLogSlide](GraphCounts/PrimeLogSlide.lean) | A shifted logarithmic sum telescopes to a binomial coefficient. |
| [PrimeLogWeight](GraphCounts/PrimeLogWeight.lean) | Apply partial summation to a decreasing weight. |
| [PrimeLogPhi](GraphCounts/PrimeLogPhi.lean) | Replace part sizes by totients in the entropy estimate. |
| [PrimePhiEntropy](GraphCounts/PrimePhiEntropy.lean) | Bound the number of admissible tangent vectors. |
| [PrimeProductScale](GraphCounts/PrimeProductScale.lean) | The uniform square-root exponent for the product upper bound. |
| [PrimeCPRank](GraphCounts/PrimeCPRank.lean) | A sum of s products has rank at most s on every rectangular set of valid inputs. |
| [PrimeCPBlock](GraphCounts/PrimeCPBlock.lean) | A single weight class suffices for an approximate lower bound. |
| [PrimeCPCopies](GraphCounts/PrimeCPCopies.lean) | Amplify the separation quadratically by repeating both sides. |
| [PrimeCPBound](GraphCounts/PrimeCPBound.lean) | A lower bound with losses independent of the repetition count. |
| [PrimeCPOdds](GraphCounts/PrimeCPOdds.lean) | Build an odd alphabet with large totients using the second moment. |
| [PrimeCPBudget](GraphCounts/PrimeCPBudget.lean) | Choose the replication count and absorb the polynomial weight loss. |
| [PrimeCPLower](GraphCounts/PrimeCPLower.lean) | The uniform lower bound for products with rational factors of any signs. |
| [PrimeCPScale](GraphCounts/PrimeCPScale.lean) | Matching upper and lower bounds for pointwise multiplicative approximation. |
| [PrimeSlice](GraphCounts/PrimeSlice.lean) | Restrict an approximate matrix to a rectangle of legal inputs. |
| [PrimeSliceRank](GraphCounts/PrimeSliceRank.lean) | A scaled energy criterion without the factor for a weight tag. |
| [PrimeMatch](GraphCounts/PrimeMatch.lean) | Balance the cost of two unequal lengths by repeating the shorter one. |
| [PrimeMatchRank](GraphCounts/PrimeMatchRank.lean) | Use all repetitions of a fixed original weight with a common padding. |
| [PrimeMatchFiber](GraphCounts/PrimeMatchFiber.lean) | The residual is separated from at least one of the exchanged lengths. |
| [PrimeMatchAxis](GraphCounts/PrimeMatchAxis.lean) | Recover the missing prime factor in the residual distance. |
| [PrimeMatchTree](GraphCounts/PrimeMatchTree.lean) | Apply the unequal repetition argument at a balanced subtree. |
| [PrimeMatchBudget](GraphCounts/PrimeMatchBudget.lean) | Choose the two replication counts as functions of n and precision u. |
| [PrimeMatchSharp](GraphCounts/PrimeMatchSharp.lean) | Tree width at every precision through exponential distortion at order n. |
| [PrimeRoundTree](GraphCounts/PrimeRoundTree.lean) | Bounds the loss from recursively rounding counts of divisible lengths. |
| [PrimeRoundSplit](GraphCounts/PrimeRoundSplit.lean) | Projects both sides of a prime split onto their common smooth divisors. |
| [PrimeRoundCharge](GraphCounts/PrimeRoundCharge.lean) | Proves the mass inequalities and exact cross exponent for the two projections. |
| [PrimeRoundCross](GraphCounts/PrimeRoundCross.lean) | Bounds the error at one binary split with asymmetric rounding steps. |
| [PrimeRoundEnergy](GraphCounts/PrimeRoundEnergy.lean) | Sums errors once per pair of leaves by induction on the hierarchy. |
| [PrimeRoundTotal](GraphCounts/PrimeRoundTotal.lean) | Combines omission of large cross terms with the rounding bound. |
| [PrimeRoundValue](GraphCounts/PrimeRoundValue.lean) | Converts the integer error bound to a pointwise multiplicative guarantee. |
| [PrimeSplitBuild](GraphCounts/PrimeSplitBuild.lean) | Splices two nonempty sets of lengths at a prime threshold. |
| [PrimeSplitHeight](GraphCounts/PrimeSplitHeight.lean) | Bounds the height by binary search on each successive prime. |
| [PrimeRoundPlan](GraphCounts/PrimeRoundPlan.lean) | Constructs one hierarchy for all partitions and proves approximation_exists. |
| [PrimePhiRatio](GraphCounts/PrimePhiRatio.lean) | Bounds the ratio of length to totient by a bit length plus one. |
| [PrimeRoundBag](GraphCounts/PrimeRoundBag.lean) | Recovers vector entries from a smooth partition and compares its count to the principal term. |
| [PrimeRoundChannel](GraphCounts/PrimeRoundChannel.lean) | Proves the normalized charge and the cardinality bound for one ancestor. |
| [PrimeRoundMessage](GraphCounts/PrimeRoundMessage.lean) | Counts the full message using one shared mass index. |
| [PrimeWireGate](GraphCounts/PrimeWireGate.lean) | Realizes finite deterministic transitions by rational bilinear maps. |
| [PrimeWireMerge](GraphCounts/PrimeWireMerge.lean) | Computes a cross term and forwards the remaining ancestor vectors. |
| [PrimeWireTree](GraphCounts/PrimeWireTree.lean) | Compiles a hierarchy with limited mass into a contraction of bounded width. |
| [PrimeWireScalar](GraphCounts/PrimeWireScalar.lean) | Appends the remaining scalar factors without widening the tree. |
| [PrimeWireUpper](GraphCounts/PrimeWireUpper.lean) | Proves existence of a rational tree at each precision for all graph orders. |
| [PrimeWireBudget](GraphCounts/PrimeWireBudget.lean) | Absorbs the cost of extra vectors and mass indices into a dyadic shift. |
| [PrimeWireSharp](GraphCounts/PrimeWireSharp.lean) | Bounds the least attained width from both sides uniformly in graph order. |
| [PrimeDirectSum](GraphCounts/PrimeDirectSum.lean) | Adds ranks of independent rectangular blocks and factors a matrix through a padded basis. |
| [PrimeShiftScale](GraphCounts/PrimeShiftScale.lean) | Separates the exact change in the tensor under fixed additions on each side. |
| [PrimeShiftBlock](GraphCounts/PrimeShiftBlock.lean) | Finds a translated rectangle with a small share of the total rank. |
| [PrimeShiftSlice](GraphCounts/PrimeShiftSlice.lean) | Reuses coordinates of translated blocks on complementary weights. |
| [PrimeMaskedCut](GraphCounts/PrimeMaskedCut.lean) | Transfers a cut with exact support to a slice at smaller order. |
| [PrimeMaskedLower](GraphCounts/PrimeMaskedLower.lean) | Extracts a linear factor in the graph order using disjoint weight translations. |
| [PrimeTagGate](GraphCounts/PrimeTagGate.lean) | Lifts a bilinear gate to truncated weight convolution. |
| [PrimeTagTree](GraphCounts/PrimeTagTree.lean) | Imposes the exact support on an arbitrary read-once tree. |
| [PrimeMaskedSharp](GraphCounts/PrimeMaskedSharp.lean) | Bounds the minimum width after normalization by the graph order. |
| [PrimePositiveMask](GraphCounts/PrimePositiveMask.lean) | Shows that each live nonnegative product is supported on a single partition. |
| [PrimePositiveExact](GraphCounts/PrimePositiveExact.lean) | Proves a matching nonnegative expansion with one term per partition. |
| [PrimeWeightFilter](GraphCounts/PrimeWeightFilter.lean) | Constructs a rational product expansion of the exact weight test by interpolation. |
| [PrimeSignedMask](GraphCounts/PrimeSignedMask.lean) | Enforces exact support on a signed product expansion. |
| [PrimeSignedCut](GraphCounts/PrimeSignedCut.lean) | Uses weight shifts by ones and twos on an even versus odd cut. |
| [PrimeSignedScale](GraphCounts/PrimeSignedScale.lean) | Bounds signed product complexity with exact support at every large precision. |
| [PrimeSubstitute](GraphCounts/PrimeSubstitute.lean) | Cancels at least one coordinate per independent direction by simultaneous substitution. |
| [PrimeStaircase](GraphCounts/PrimeStaircase.lean) | Completes different positive weights by ones to obtain a triangular independence test. |
| [PrimePeel](GraphCounts/PrimePeel.lean) | Eliminates product terms while preserving the nonzero boundary and all heavier zeros. |
| [PrimeFreshBits](GraphCounts/PrimeFreshBits.lean) | Finds consecutive attainable weights outside all previously used lengths. |
| [PrimePeelBound](GraphCounts/PrimePeelBound.lean) | Iterates substitution on disjoint groups while reserving length one. |
| [PrimeSupportScale](GraphCounts/PrimeSupportScale.lean) | Proves a nearly quadratic lower bound for the signed complexity of the weight test. |
| [PrimeMissingMoment](GraphCounts/PrimeMissingMoment.lean) | Saves one interpolation node because the remaining weight cannot equal one. |
| [PrimeSmallLeak](GraphCounts/PrimeSmallLeak.lean) | Chooses a common rational scale to make all excess weights arbitrarily small. |
| [PrimeBorderUpper](GraphCounts/PrimeBorderUpper.lean) | Constructs a uniform absolute approximation to the weight test with n products. |
| [PrimeBorderRank](GraphCounts/PrimeBorderRank.lean) | Proves that exactly n signed products suffice at each sufficiently small positive tolerance. |
| [PrimeSwapValue](GraphCounts/PrimeSwapValue.lean) | Exchanges a single coordinate to make two illegal assignments without changing the product of their local values. |
| [PrimeBorderPositive](GraphCounts/PrimeBorderPositive.lean) | Shows that near-zero errors preserve the nonnegative partition lower bound. |
| [PrimePencil](GraphCounts/PrimePencil.lean) | Uses two slices of a minimal product expansion to produce a diagonalizable ratio. |
| [PrimePencilError](GraphCounts/PrimePencilError.lean) | Controls the ratio of a perturbed shift and a perturbed identity entrywise. |
| [PrimePencilTrace](GraphCounts/PrimePencilTrace.lean) | Bounds every real diagonal parameter via the trace of the square. |
| [PrimePencilIterate](GraphCounts/PrimePencilIterate.lean) | Tracks a column under successive approximate shifts. |
| [PrimePencilCost](GraphCounts/PrimePencilCost.lean) | Bounds absolute term contributions at a specified entry of the first slice. |
| [PrimeFourSlices](GraphCounts/PrimeFourSlices.lean) | Reserves lengths one and four and constructs the identity and shift slices. |
| [PrimeCancellation](GraphCounts/PrimeCancellation.lean) | Proves unavoidable cancellation for any minimal signed weight approximation. |
| [PrimeCenterNodes](GraphCounts/PrimeCenterNodes.lean) | Cancels the next leading moment using nonzero nodes with zero sum. |
| [PrimeCenterDual](GraphCounts/PrimeCenterDual.lean) | Recovers all required moments and the extra weight using a zero node. |
| [PrimeCenterProducts](GraphCounts/PrimeCenterProducts.lean) | Implements centered interpolation with local cutoffs and a uniform mass bound. |
| [PrimeCenterScale](GraphCounts/PrimeCenterScale.lean) | Proves quadratic leakage and bounds absolute term contributions. |
| [PrimeCenterCost](GraphCounts/PrimeCenterCost.lean) | Selects a rational damping parameter within a factor two of the desired scale. |
| [PrimeMomentTrace](GraphCounts/PrimeMomentTrace.lean) | Bounds the trace of the perturbed shift by two using absolute row sums. |
| [PrimePowerForm](GraphCounts/PrimePowerForm.lean) | Defines the power model and probes its first two translated weight tables. |
| [PrimePowerMatrix](GraphCounts/PrimePowerMatrix.lean) | Bounds the sum of squared nodes for any minimal power approximation. |
| [PrimePowerSharp](GraphCounts/PrimePowerSharp.lean) | Determines the sharp exponent of the cancellation cost in the power model. |
| [PrimeFlipAverage](GraphCounts/PrimeFlipAverage.lean) | Selects a summand with small total mass on one-coordinate neighbors. |
| [PrimeFlipMass](GraphCounts/PrimeFlipMass.lean) | Turns the flip estimate into a product probability lower bound. |
| [PrimeFlipCube](GraphCounts/PrimeFlipCube.lean) | Packs subsets of allowed lengths and normalizes the selected products. |
| [PrimeConstantError](GraphCounts/PrimeConstantError.lean) | Proves an exponential lower bound in the square root of n at constant error. |
| [PrimeNeighborWeights](GraphCounts/PrimeNeighborWeights.lean) | Bounds the sum of reciprocal square roots over replacement multiplicities. |
| [PrimeNeighborSum](GraphCounts/PrimeNeighborSum.lean) | Charges all off-diagonal one-coordinate replacements to a linear budget. |
| [PrimeNeighborPeak](GraphCounts/PrimeNeighborPeak.lean) | Finds a strict weighted maximum for every valid partition. |
| [PrimeLinearStability](GraphCounts/PrimeLinearStability.lean) | Preserves the full partition count for nonnegative error below one over 6n plus one. |
| [PrimeStarPoints](GraphCounts/PrimeStarPoints.lean) | Splits the partitions into an all-ones center, its spokes and a remainder. |
| [PrimeStarCorners](GraphCounts/PrimeStarCorners.lean) | Locates the four entries of each product on a spoke. |
| [PrimeStarLeak](GraphCounts/PrimeStarLeak.lean) | Bounds leakage uniformly by disjointness of the off-diagonal weights. |
| [PrimeStarTerms](GraphCounts/PrimeStarTerms.lean) | Factors each table into nonnegative rational local functions. |
| [PrimeStarDrop](GraphCounts/PrimeStarDrop.lean) | Saves one term at an explicit inverse square root error. |
| [PrimeDownMenu](GraphCounts/PrimeDownMenu.lean) | Bounds the number of strictly lower multiplicities needed to separate a partition. |
| [PrimeDownCharge](GraphCounts/PrimeDownCharge.lean) | Bounds simultaneous contributions at two distinct partitions. |
| [PrimeMissingOwner](GraphCounts/PrimeMissingOwner.lean) | Proves peak and sum of squares obstructions at any missed partition. |
| [PrimeStarMatch](GraphCounts/PrimeStarMatch.lean) | Characterizes exactly when a term can be saved with a large contribution per term. |
| [PrimeRootSeries](GraphCounts/PrimeRootSeries.lean) | Telescopes the sum of a square-root singularity with a rational tail. |
| [PrimeRootPrice](GraphCounts/PrimeRootPrice.lean) | Bounds a local replacement cost by an exponential. |
| [PrimeRootPrior](GraphCounts/PrimeRootPrior.lean) | Builds the reference weights for nonzero multiplicities. |
| [PrimeRootBudget](GraphCounts/PrimeRootBudget.lean) | Sums the local exponents uniformly over all partitions. |
| [PrimePriorMass](GraphCounts/PrimePriorMass.lean) | Normalizes product mass and selects one term by arithmetic and geometric means. |
| [PrimePriorRow](GraphCounts/PrimePriorRow.lean) | Controls weighted replacement sums with an exact diagonal. |
| [PrimePriorIdentity](GraphCounts/PrimePriorIdentity.lean) | Factors neighbor costs without dividing by a local value. |
| [PrimePriorCover](GraphCounts/PrimePriorCover.lean) | Converts local costs to a covering inequality for the partition count. |
| [PrimeVanishingError](GraphCounts/PrimeVanishingError.lean) | Proves a uniform logarithmic loss bound of order square root of n times error. |
| [PrimeResidueKeys](GraphCounts/PrimeResidueKeys.lean) | Bounds false acceptances using the product of distinct accepting primes. |
| [PrimeResidueProduct](GraphCounts/PrimeResidueProduct.lean) | Implements a projection by local zero-one factors with a rational scale. |
| [PrimeResidueAverage](GraphCounts/PrimeResidueAverage.lean) | Computes the exact number of projected terms and the uniform error guarantee. |
| [PrimeResidueSize](GraphCounts/PrimeResidueSize.lean) | Bounds distinct keys using a product of finite geometric series. |
| [PrimeResidueSaving](GraphCounts/PrimeResidueSaving.lean) | Combines the nonnegative approximation with an Euler product cost bound. |
| [PrimeResidueCover](GraphCounts/PrimeResidueCover.lean) | Uses simultaneous coverage to sharpen the false-acceptance cutoff to kn. |
| [PrimeResidueScaled](GraphCounts/PrimeResidueScaled.lean) | Balances the acceptance weights and gives an improved finite error certificate. |
| [PrimeCoinTail](GraphCounts/PrimeCoinTail.lean) | Bounds individual binomial atoms in the lower tail by exponential tilting. |
| [PrimeCoinShift](GraphCounts/PrimeCoinShift.lean) | Proves an explicit comparison with a translated binomial atom. |
| [PrimeCoinLayer](GraphCounts/PrimeCoinLayer.lean) | Transfers the comparison to weight levels with a common shift. |
| [PrimeCoinSelect](GraphCounts/PrimeCoinSelect.lean) | Bounds the probability of selecting too few independent fair coins. |
| [PrimeCoinMixture](GraphCounts/PrimeCoinMixture.lean) | Combines independent selections and arbitrary conditional offsets in a finite comparison. |
| [GridLayout](GraphCounts/GridLayout.lean) | Instantiates a six-coordinate numbered layout for the grid and all copy checks. One graph-query menu counts its labelings, with a polynomial query bound for fixed alphabets and rule. Source and link tables are still free in this count. |
| [GridCopies](GraphCounts/GridCopies.lean) | All grid atom occurrences, including input, movement and endpoint tests, use disjoint storage and read coordinates within six positions. For fixed source relations and coherent permutations, the occurrence tables and grid truth labels have a unique joint extension exactly for legal grids. |
| [GridStorage](GraphCounts/GridStorage.lean) | Coordinates 4 and 5 store a cell predicate. On the six-coordinate domain, conflict scores force all three grid reads on (0,2), (0,3) and (1,2) to match that predicate under the given role permutations. |
| [GridClause](GraphCounts/GridClause.lean) | A single Boolean clause on two times and two tape positions expresses initialization, symbol updates, head movement and acceptance. For a given input tape, grid and markers, its consistent truth labeling exists uniquely exactly when the grid is legal. |
| [MarkerClause](GraphCounts/MarkerClause.lean) | Six projected Boolean atoms on three coordinates enforce all marker compatibility conditions. Together with three cycle counts, zero conflict scores uniquely certify the correct markers for a given strict order. The common radius suffices for K ≥ 3. |
| [MarkerGroups](GraphCounts/MarkerGroups.lean) | Cycle counts give exact unary and binary relation sizes. Under the universal order constraints, three cycle counts certify the endpoint and successor tables. For a fixed fitting assignment with these markers and a shared time and tape order, the associated grids correspond bijectively to accepted witnesses. |
| [OrderMarkers](GraphCounts/OrderMarkers.lean) | On a strict order of n+1 points, universal constraints and table sizes 1, 1 and n uniquely determine the first point, last point and successor pairs. After these checks, head movement uses only table membership and equality. |
| [TapeOrder](GraphCounts/TapeOrder.lean) | On a finite ordered tape, moves use adjacency and stay at an endpoint when directed outwards. For fixed strict time and tape orders, grids satisfying the relational cell updates are in bijection with accepting witnesses for that bounded machine. |
| [TapeCells](GraphCounts/TapeCells.lean) | For a deterministic single-head rule and a supplied map from positions and directions to destinations, local symbol and state-arrival checks force every tape cell at the next time. With an encoded initial configuration, the cell tableaux are in bijection with accepting witnesses. |
| [OrderedRuns](GraphCounts/OrderedRuns.lean) | Initial, transition and acceptance checks use the first, successive and last elements of the supplied binary time order. For each fixed order these tableaux correspond bijectively to accepting witnesses; counting the order as well contributes exactly (t+1)!. |
| [OrderTables](GraphCounts/OrderTables.lean) | Counting predecessors recovers a unique permutation from a strict total order table. The immediate-successor formula holds exactly at consecutive ranks. Using the binary predicate in place of an enumeration gives the same factorial multiplicity for abstract tableaux. |
| [Tableau](GraphCounts/Tableau.lean) | Unique extension of truth vectors, the bijection between coherent role links and free permutations, and the exact count of deterministic accepting tableaux with explicit domain enumerations and role links. |

The one-mark variant uses a finite set of distinct primes P in [lo, hi], a prime t greater than twice hi, and d = 2t times the product of P. A cycle length x less than d/2 is valid if d/p divides x for some p in P. For c cycles the test is hi times the sum of gcd(d,x) at least cd. The closeness hypothesis and all size restrictions are explicit in `OneMark.threshold`. The manuscript uses a different multi-divisor construction.

## What the tape reduction proves

For a fixed finite tape alphabet, finite control, transition rule, initial state and accepting states, take m = d + 1 tape cells and d deterministic steps. The head starts at the first cell and stays in place on attempts to leave the interval. All initial tapes are counted. The time and space coordinates use the same order.

In [TapeOracle](GraphCounts/TapeOracle.lean), `count_tapes` evaluates the graph-count expression to (m!)^6 times the number of accepting tapes. One factorial comes from the order and five from the independent role permutations. SourceLayout proves that the remaining tables are forced. The explicit expression `recoverTapes` divides out this multiplicity. The theorems `budget_poly`, `query_subset`, `bitBudget_poly` and `prefix_bits` bound the graph indices, the number of distinct queries and the total answer length by polynomials in m. The constants depend on the fixed machine.

## Prescribed certificates

[CertificateOracle](GraphCounts/CertificateOracle.lean) specializes the construction to the two input tracks of the manuscript. For a fixed injection of pairs in Bool × Option Bool into the tape alphabet, the first track is true on the initial n cells. The second contains the q certificate bits followed by blank symbols. The hypotheses n ≤ d+1 and q ≤ d+1 allow either track to be empty or to fill the tape. Theorem `recover_certificates` evaluates a specific expression on the graph prefix and returns exactly the number of accepted binary strings of length q. Both the size of the prefix and the bound for the unfiltered enumeration of statistic targets depend only on the fixed machine and the time bound. See `prefix_poly`, `bits_poly`, `bits_le`, `terms_poly` and `raw_terms_le`.

## Arithmetic and enumeration bounds

[TupleWork](GraphCounts/TupleWork.lean) sums a unit-cost charge for the joint solver over the unfiltered histogram of each selected target. It counts recursive calls, oracle reads and Newton row operations. [HistogramTrace](GraphCounts/HistogramTrace.lean) bounds scaled samples along all the branches. [DigitBounds](GraphCounts/DigitBounds.lean) treats the dilation digits. [VerifierBounds](GraphCounts/VerifierBounds.lean) bounds the two normalization dividends and arbitrary partial sums before dividing by the order and link multiplicity. These bounds apply to correct graph answers.

[JointCost](GraphCounts/JointCost.lean) proves a polynomial bound for the numerical kernels of the recursive solver at any fixed mark depth. The traced solver agrees with `solve` on arbitrary answers. The cost theorem assumes valid calls and correct graph answers on the requested indices. Each addition, truncated subtraction, multiplication, division or remainder of operands x and y costs (1 + bits(x) + bits(y))². Factorials, powers and binomials expand into elementary operations. The charge excludes plan construction, shifts of mark targets, memory access and control flow.

[NumericalProfile](GraphCounts/NumericalProfile.lean) proves `UnaryVerifier.numerical_profile`. Given a correct graph-count prefix, the instrumented computation returns the witness count with polynomial arithmetic charge. It covers the selected histogram cells, dilation reversal, merging, normalization, summation over accepted targets and division by the final multiplicity. The proof also identifies its value with the direct decoder on arbitrary answers. The instrumentation uses finite sets with an unspecified list order. The bound works for any such order.

[ListDecoder](GraphCounts/ListDecoder.lean) implements explicit list scans of the rectangular target and histogram spaces. [ScanProfile](GraphCounts/ScanProfile.lean) bounds construction and visits, including cached intermediate tables. Its theorem `UnaryVerifier.list_profile` combines correctness of the list decoder with a polynomial bound on these counts, the separate numerical instrumentation and the earlier resource counters. These are separate measures of equivalent formulas. They do not measure elapsed time or every operation of the executable.

[BinaryWork](GraphCounts/BinaryWork.lean) implements the five arithmetic operations on little-endian Boolean lists. `Binary.event_out` proves canonical output for each event. `Binary.trace_le` bounds the sum of the word traversal counters by ten times the arithmetic charge. These counters cover the ripple loop, shift-and-add multiplication, long division and trimming. They assume canonical operands are available. They exclude storage management, locating operands and compiling the decoder to a bit machine.

[EventProfile](GraphCounts/EventProfile.lean) retains a log of every event charged in the numerical profile. Its theorem `UnaryVerifier.event_profile` bounds the combined operand and result volume and binary traversal count by a polynomial in the unary input. The log records operands for accounting. It has no operand addresses or dependency order and cannot by itself serve as a machine program.

[FilterProfile](GraphCounts/FilterProfile.lean) bounds arithmetic and comparison fees for all histogram candidates per retained target. [CellCheck](GraphCounts/CellCheck.lean) proves agreement with the actual list filter. The upper bound pays for both sides of conjunctions and includes discarded cells. It assumes the tags, group scales and cell weights are already available.

[SetupProfile](GraphCounts/SetupProfile.lean) adds a separate bound for the trial-division search predicates, tag generation, group scales, matrix weights, merged sizes, histogram tests and candidate-list counters. The estimates include all candidates of the specified searches, even where a first successful result would suffice. They use the fixed dimension of a verifier and assume shared precomputation.

[Screening](GraphCounts/Screening.lean) replaces the target predicate in the compiler by a finite test compiled once per verifier. Its bit string is unchanged. The screening bound counts the raw symmetry tests, all symmetric boxes, prime-prefix statistics and the fixed arithmetic predicates. The test uses a power for the number of rows in a relation block. Coordinates of prime bands, the radius and the denominator are read as precomputed parameters.

[CorrectionProfile](GraphCounts/CorrectionProfile.lean) charges the scans and arithmetic for the common correction once per input. For a nonempty schema of size $s$, each prime in a coordinate occurs in $m^{s-1}$ row products. The compiler therefore multiplies the coordinate products and takes a single power. The empty schema contributes one. The resulting bits agree with the original program for every input.

[PreparedJoint](GraphCounts/PreparedJoint.lean) builds the same register program using explicit sample coordinates, a finite table of shifted targets and cached leaf addresses. [PreparedCost](GraphCounts/PreparedCost.lean) proves a polynomial bound for this arithmetic over the entire call tree at fixed mark depth. The bound includes Euclidean remainders. It excludes table access, construction of register wiring and literal computations inside the interpolation kernels.

[PreparedProfile](GraphCounts/PreparedProfile.lean) combines the preparation bound for all retained cells with correction, screening, setup, program length and execution. The first projection of `FiniteDecoder.assemble` is the emitted bit string. The second records the correction and joint preparation charges.

[LiteralExpr](GraphCounts/LiteralExpr.lean) separates constant evaluation from run-time gates. Their charges add up to the exact scalar trace cost. [JointFormula](GraphCounts/JointFormula.lean) extends the cached builder with literal generation for sampling, both Newton interpolations, marked digits and restoration. It emits the same code. Its fee is bounded by the preparation charge plus the numerical trace for any valid answer vector.

[GeneratedProfile](GraphCounts/GeneratedProfile.lean) combines these bounds with traced length expressions, constants for digit extraction and normalization, and the final divisor. The generator emits the original bit string on every input. The fee projection has a polynomial bound for every fixed finite decoder. The combined verifier theorem also bounds the separately defined screening and setup charges and the interpreter work on correct answers.

[LinearKeep](GraphCounts/LinearKeep.lean) replaces repeated suffix traversals by a single pass. For $g$ gates the visit count drops from $(g^2+5g+2)/2$ to $g+1$, with identical code. [RegisterTree](GraphCounts/RegisterTree.lean) counts visits in a typed composition tree with $s$ nodes. Its interpreter visits at most $s(5g+11)$ tree and code constructors. These visits do not measure the evaluation of functions stored in return nodes.

[TreeProfile](GraphCounts/TreeProfile.lean) constructs the entire decoder as a composition tree. With $g$ gates it has at most $26g+2$ nodes. For an emitted bit string of length $L$, the visit count is at most $(26L+2)(5L+11)$. The proof includes empty sums and zero-degree samples. The two projections used for arithmetic and for wiring are separate implementations that emit identical bits.

[DirectProfile](GraphCounts/DirectProfile.lean) uses permanent register numbers and a reversed instruction list. Every arithmetic operand follows a single chain of source maps, of depth at most one plus the tree size. The count of tree visits and path steps, including the output lookup, is quadratic in emitted length. The stack program is identical to the original one. A step through a source map counts one application of that map. Its internal computation and physical memory access require separate bounds.

[FlatProfile](GraphCounts/FlatProfile.lean) charges literal conversion by division and remainder, integer address arithmetic, instruction counters and the final bit writes. Serialization writes each bit exactly once. The combined bound also includes the lookup paths of the direct compiler.

[UnifiedBuilder](GraphCounts/UnifiedBuilder.lean) constructs the tree and its static arithmetic charge together, then compiles the tree directly. [WordReduction](GraphCounts/WordReduction.lean) gives one decoder for each unary counting function or language in the verifier model. The decoder is fixed before the oracle and its cost bound. It collects the prefix, executes the emitted bit string and returns a counter. For correct binary answers with polynomial declared cost, this counter has a polynomial bound. The counter includes the prefix, builder and metered interpreter. Screening and setup are still separate estimates. The oracle cost is supplied by the caller.

[IntegratedWords](GraphCounts/IntegratedWords.lean) incorporates the charged scans into the same computation. `integrated_counting` and `integrated_language` give bounds of the form $C(n+1)^d$ for the returned counters. The proof covers rejected cells, nonsymmetric boxes, failed target tests and the empty target list. The setup counter describes one setup per retained family. It does not certify sharing in the Lean runtime.

## Machine simulation for structured programs

[WhileTape](GraphCounts/WhileTape.lean) proves `While.to_tape` and `While.polynomial`. A structured program with finitely many Boolean stacks, input length $n$ and dispatch bound $T$ yields a fixed single-tape transducer with time $(T+1)(2n+T+3)$. Every output bit is preserved. [FinitePC](GraphCounts/FinitePC.lean) proves the control set finite even for nested loops. This is a generic simulation theorem. Applying it to the graph decoder requires a structured program and a bound on its dispatch count.
