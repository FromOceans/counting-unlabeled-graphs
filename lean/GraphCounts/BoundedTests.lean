import GraphCounts.FamilyPredicate
import GraphCounts.FamilySum

/-! Bounded quantification and cardinality in unary, including trial division. -/
namespace GraphCounts.While.Params
open Finset Decode
variable {X : Type} {C : Params X} {n : X → ℕ}

theorem count_below (a : C.Small n) (p : X → ℕ → Prop) [∀ z i, Decidable (p z i)]
    (b : (extend a).Checks (fun z => p z.1 z.2.val)) :
    C.Small (fun z => ((range (n z)).filter (p z)).card) := by
  have h := sum a (fun z i => if p z i then 1 else 0)
    (b.choose (Large.const _ 1) (Large.const _ 0))
  simp only [sum_boole,Nat.cast_id] at h
  refine h.small a (fun z => ?_)
  exact (card_filter_le _ _).trans_eq (card_range _)

theorem all_below (a : C.Small n) (p : X → ℕ → Prop)
    (b : (extend a).Checks (fun z => p z.1 z.2.val)) :
    C.Checks (fun z => ∀ i < n z, p z i) := by
  classical
  apply ((count_below a (fun z i => ¬p z i) b.not).eq (Small.const C 0)).congr
  intro z
  simp [Finset.filter_eq_empty_iff]

theorem Small.prime (a : C.Small n) : C.Checks (fun z => (n z).Prime) := by
  have i := index_small a
  have t := all_below a (fun z j => j < 2 ∨ n z % j ≠ 0)
    ((i.lt (Small.const _ 2)).or (((a.weaken a).mod i).eq (Small.const _ 0)).not)
  apply (((Small.const C 2).le a).and t).congr
  intro z
  rw [← Trial.prime_iff]
  simp [Trial.prime]

theorem Small.primeCount (a : C.Small n) :
    C.Small (fun z => (initialPrimes (n z)).card) :=
  count_below a (fun _ i => i.Prime) (index_small a).prime

end GraphCounts.While.Params
