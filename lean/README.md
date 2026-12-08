# Lean proofs for the counting reduction

This is a partial formalization of [The Complexity of Counting Unlabeled Graphs](../counting-unlabeled-graphs.pdf), based on manuscript commit `a02361e`. The main hardness theorem is still open **in this formalization**. The current modules verify parts of the reduction, with the outstanding premises listed below.

## Main verified reduction

[Reduction.lean](GraphCounts/Reduction.lean) proves `recoverA_correct`. For 0 ≤ c ≤ n put d = n − c. Given the graph counts at the 2d+1 positions returned by `query d`, the executable function `recoverWeight` returns the sum of 2^E over all permutations of n vertices with exactly c vertex cycles. Here E counts the actual orbits on unordered pairs. Every query is fixed before receiving any answers. The theorem `query_bound` bounds the largest index by 64(n+1)² + 2n.

The proof handles d = 0 using a(0). For d > 0 it reads the normalized layer at consecutive indices starting at 64(d+1)². Extending a permutation by fixed points preserves its normalized weight. Grouping by exact support gives the binomial expansion at **every** nonnegative argument, including those below the first query. Finite differences recover the coefficients. Evaluating at n and undoing the normalization gives A(n,c) directly. This proves the oracle identity in Lemma 3. A machine-level polynomial running-time proof remains outstanding.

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
| [Tableau](GraphCounts/Tableau.lean) | Unique extension of truth vectors, the bijection between coherent role links and free permutations, and the exact count of deterministic accepting tableaux with explicit domain enumerations and role links. |

The one-mark variant uses a finite set of distinct primes P in [lo, hi], a prime t greater than twice hi, and d = 2t times the product of P. A cycle length x less than d/2 is valid if d/p divides x for some p in P. For c cycles the test is hi times the sum of gcd(d,x) at least cd. The closeness hypothesis and all size restrictions are explicit in `OneMark.threshold`. The manuscript uses a different multi-divisor construction.

## Outstanding work

The full chain still requires constructing narrow prime intervals for row codes, connecting the prime segment scores to auxiliary prefix groups, linking the cell labeling equivalence to the constrained shape families and relation assignments, and the compilation of a machine to local first-order constraints. A configuration in the tableau file is an abstract state. The explicit domain enumeration in that file still needs to be related to the first-order order predicate. The repository does not yet formalize the computational cost model, bit bounds for intermediate computations or the end-to-end nonadaptive reduction. No placeholder theorem asserts the full result.
