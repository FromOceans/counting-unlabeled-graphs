import GraphCounts.CorrectionMachine

/-! Machine tests for the prime prefixes, row labels and matrix scores. -/
namespace GraphCounts.While.Params
open Finset Decode Decode.Row
variable {X I : Type} {C : Params X} {m r : X → ℕ}
variable {k : ℕ} {n : X → Fin k → ℕ} {u : X → Target k}

theorem Checks.onSet (s : Finset I) (p : X → I → Prop)
    (h : ∀ i, C.Checks (fun z => p z i)) :
    C.Checks (fun z => ∀ i ∈ s, p z i) := by
  simpa only [mem_toList] using Checks.all s.toList p (fun i _ => h i)

theorem Small.primeMass (a : C.Small m) :
    C.Small (fun z => ∑ j ∈ initialPrimes (m z), j) := by
  have i := index_small a
  have e := sum a (fun _ j => if j.Prime then j else 0)
    (i.prime.choose i.large (Large.const _ 0))
  refine Large.small ?_ (a.mul a) ?_
  · simpa only [initialPrimes,sum_filter] using e
  · intro z
    have le : (initialPrimes (m z)).card ≤ m z :=
      (card_filter_le _ _).trans_eq (card_range _)
    calc
      _ ≤ ∑ _j ∈ initialPrimes (m z), m z :=
        sum_le_sum (fun _ hj => (mem_range.mp (mem_filter.mp hj).1).le)
      _ ≤ _ := by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ le

theorem prefix_check (a : ∀ i, C.Small (fun z => n z i)) (b : C.TargetData u)
    (i : Fin k) (w : C.Small m) :
    C.Checks (fun z => prefixTest (n z) (u z) i (m z) = true) := by
  simp only [prefixTest,decide_eq_true_eq]
  have c := b.cycles i
  exact ((b.fixed i).eq (Small.const C 0)).and ((c.eq w.primeCount).and
    (((a i).eq w.primeMass).and
      ((b.matrix i i).eq ((a i).add (c.mul (c.sub (Small.const C 1)))))))

theorem floor_small (a : C.Small r) (b : C.Small m) (S : Finset ℕ) :
    C.Small (fun z => floorProduct (fun j => (searchBand (r z) (m z) j).1) S) :=
  small_prod S (fun z j => (searchBand (r z) (m z) j).1)
    (fun j => (band_machine j a b).1)

theorem score_small (b : C.TargetData u) (h : C.Small m) (i l w : Fin k) :
    C.Small (fun z => matrixScore (u z) (m z) i l w) :=
  ((b.matrix w i).sub (b.matrix l i)).sub (h.mul (b.cycles i))

theorem row_test (a : ∀ j, C.Small (fun z => n z j)) (b : C.TargetData u)
    (h : C.Small m) (v : C.Small r) (S : Finset ℕ) (i : Fin k) (l w : ℕ → Fin k) :
    C.Checks (fun z => rowTest (n z) (u z) (m z) (r z) S i l w = true) := by
  simp only [rowTest,decide_eq_true_eq]
  have c := b.cycles i
  refine Checks.and ((a i).lt (c.succ.mul (floor_small v h S))) ?_
  apply Checks.onSet
  intro j
  have s := score_small b h i (l j) (w j)
  have q := band_machine j v h
  exact ((c.mul (q.1.sub (Small.const C 1))).le s).and
    (s.le (c.mul (q.2.sub (Small.const C 1))))

end GraphCounts.While.Params
