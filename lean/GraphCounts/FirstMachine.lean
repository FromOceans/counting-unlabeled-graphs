import GraphCounts.BoundedTests

/-! First successful candidate in a bounded scan, with zero on failure.
The time bound covers all candidates and all shorter prefixes. -/
namespace GraphCounts.While.Params
open Finset Decode

def first (n : ℕ) (p : ℕ → Prop) [DecidablePred p] :=
  ((List.range n).filter (fun i => decide (p i))).headD 0

theorem first_spec (n : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    first n p ≤ n ∧
    (∑ i ∈ range n, if p i ∧ ∀ j < i, ¬p j then i else 0) = first n p := by
  let L := (List.range n).filter (fun i => decide (p i))
  have mem (i : ℕ) : i ∈ L ↔ i < n ∧ p i := by simp [L]
  have sorted : L.Pairwise (· ≤ ·) := List.pairwise_le_range.filter _
  change L.headD 0 ≤ n ∧ _ = L.headD 0
  cases h : L with
  | nil =>
    rw [h] at mem
    refine ⟨Nat.zero_le _,sum_eq_zero ?_⟩
    intro i hi
    have e : ¬p i := fun w => List.not_mem_nil ((mem i).mpr ⟨mem_range.mp hi,w⟩)
    simp [e]
  | cons a l =>
    rw [h] at mem sorted
    have ha := (mem a).mp (by simp)
    have low (i : ℕ) (hi : i < n) (u : p i) : a ≤ i := by
      rcases List.mem_cons.mp ((mem i).mpr ⟨hi,u⟩) with rfl | e
      · exact le_rfl
      · exact (List.pairwise_cons.mp sorted).1 i e
    have w : ∀ j < a, ¬p j := fun j hj q => (not_le.mpr hj) (low j (hj.trans ha.1) q)
    refine ⟨ha.1.le,?_⟩
    rw [sum_eq_single_of_mem a (mem_range.mpr ha.1),if_pos ⟨ha.2,w⟩]
    · rfl
    intro i hi ne
    apply if_neg
    rintro ⟨u,v⟩
    exact v a (lt_of_le_of_ne (low i (mem_range.mp hi) u) (Ne.symm ne)) ha.2

variable {X : Type} {C : Params X} {n : X → ℕ}

theorem first_small (a : C.Small n) (p : X → ℕ → Prop) [∀ z i, Decidable (p z i)]
    (b : (extend a).Checks (fun z => p z.1 z.2.val))
    (c : (extend (index_small a)).Checks (fun z => p z.1.1 z.2.val)) :
    C.Small (fun z => first (n z) (p z)) := by
  have i := index_small a
  have t := all_below i (fun z j => ¬p z.1 j) c.not
  have e := sum a (fun z k => if p z k ∧ ∀ j < k, ¬p z j then k else 0)
    ((b.and t).choose i.large (Large.const _ 0))
  simp only [(first_spec _ _).2] at e
  exact e.small a (fun z => (first_spec _ _).1)

theorem Small.nextTag (a : C.Small n) : C.Small (fun z => Decode.nextTag (n z)) := by
  have b := ((Small.const C 2).mul a).add (Small.const C 1)
  have i := index_small b
  have j := index_small i
  exact first_small b (fun z k => k.Prime ∧ n z < k)
    (i.prime.and ((a.weaken b).lt i))
    (j.prime.and (((a.weaken b).weaken i).lt j))

theorem Small.primeTag (a : C.Small n) (i : ℕ) :
    C.Small (fun z => Decode.primeTag (n z) i) :=
  (a.poly (Mark.Joint.NatPolynomial.var.pow (2^i))).nextTag

end GraphCounts.While.Params
