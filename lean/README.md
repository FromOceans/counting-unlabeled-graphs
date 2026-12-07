# Lean proofs for the counting reduction

This is a partial formalization of [The Complexity of Counting Unlabeled Graphs](../counting-unlabeled-graphs.pdf), based on manuscript commit `a02361e`. The main hardness theorem is still open **in this formalization**. The current modules verify parts of the reduction, with the outstanding premises listed below.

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
| [OneMark](GraphCounts/OneMark.lean) | Alternative to the support filter in Lemma 5. For supplied prime tags it proves the gcd threshold in both directions, uniqueness of a tag and recovery of bounded vectors by congruences. |
| [Decode](GraphCounts/Decode.lean) | The shifted statistic in Lemma 4, arbitrary-length base expansion, modular peeling under an injectivity hypothesis, and the agreement floor in Lemma 6 under explicit error bounds. |
| [Tableau](GraphCounts/Tableau.lean) | Unique extension of truth vectors, the bijection between coherent role links and free permutations, and the exact count of deterministic accepting tableaux with explicit domain enumerations and role links. |

The one-mark variant uses a finite set of distinct primes P in [lo, hi], a prime t greater than twice hi, and d = 2t times the product of P. A cycle length x less than d/2 is valid if d/p divides x for some p in P. For c cycles the test is hi times the sum of gcd(d,x) at least cd. The closeness hypothesis and all size restrictions are explicit in `OneMark.threshold`. The manuscript uses a different multi-divisor construction.

## Outstanding work

The full chain still requires support interpolation, marked-cycle recovery, tag construction and mixed-statistic packing, the complete row encoding and centralizer normalization, and the compilation of a machine to local first-order constraints. A configuration in the tableau file is an abstract state. The explicit domain enumeration in that file still needs to be related to the first-order order predicate. The repository does not yet formalize the computational cost model, polynomial bit bounds or end-to-end nonadaptive reduction. No placeholder theorem asserts the full result.
