import GraphCounts.SparseDepth

namespace GraphCounts.BitLayer.Sparse
open Finset
variable {G I : Type} [AddCommGroup G] [DecidableEq I] {D t : ℕ}

def level (is : List I) (g : I → G) (f : G →+ RingAt t) : ℕ :=
  match pick is g f with
  | none => t
  | some (j,_) => j.val

theorem level_dvd {is : List I} (all : ∀ i, i ∈ is) (g : I → G) (f : G →+ RingAt t)
    {x : G} (hx : x ∈ span (advance is g f)) : 2^level is g f ∣ (f x).val := by
  unfold advance at hx
  unfold level
  cases e : pick is g f with
  | none =>
    rw [e] at hx
    rw [AddMonoidHom.mem_ker.mp (skip_zero all e hx),ZMod.val_zero]
    exact dvd_zero _
  | some jp =>
    obtain ⟨j,p⟩ := jp
    rw [e] at hx
    have h := AddMonoidHom.mem_ker.mp (step_zero (picked all e).1 hx)
    change reduceAt j (f x) = 0 at h
    rw [← ZMod.val_eq_zero,reduce_val] at h
    exact (Nat.pow_dvd_pow 2 (Nat.le_succ j.val)).trans (Nat.dvd_of_mod_eq_zero h)

def onSet (S : Finset (Fin (D+1))) (x : Vec D t) := ∀ k ∉ S, x k = 0

def restrictTo (S : Finset (Fin (D+1))) (t : ℕ) : Vec D t →+ (S → RingAt t) where
  toFun x i := x i.val
  map_zero' := rfl
  map_add' _ _ := rfl

theorem supported_rank {L : AddSubgroup (Vec D t)} {S : Finset (Fin (D+1))}
    (sup : ∀ x ∈ L, onSet S x) (b : ℕ) : rankAt L b ≤ S.card := by
  rw [← Fintype.card_coe S,← Nat.card_eq_fintype_card]
  apply digit_bound L (restrictTo S t)
  intro x hx _ e i
  have z : x i = 0 := by
    by_cases hi : i ∈ S
    · exact congrFun e ⟨i,hi⟩
    · exact sup _ hx i hi
  rw [z,ZMod.val_zero]
  exact dvd_zero _

def selected {w : ℕ} (f : Fin w → G →+ RingAt t) (P : Finset (Fin w)) :
    G →+ (P → RingAt t) where
  toFun x i := f i.val x
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp

/-- A bound on denominators for the inverse block implies the cumulative
version of the sorted-depth inequality, with no choice of a Smith basis. -/
theorem block_rank {L : AddSubgroup (Vec D t)} {w B : ℕ}
    (f : Fin w → Vec D t →+ RingAt t) (a : Fin w → ℕ)
    (seen : ∀ i, ∀ x ∈ L, 2^a i ∣ (f i x).val)
    (detect : ∀ b, b+B < t → ∀ x ∈ L,
      (∀ i, 2^(b+B+1) ∣ (f i x).val) → deep (b+1) x)
    (le : ∀ b, rankAt L b ≤ w) (cap : ∀ i, a i ≤ t) (b : ℕ) :
    rankAt L b ≤ (univ.filter fun i => a i ≤ b+B).card := by
  by_cases h : b+B < t
  · rw [← Fintype.card_coe,← Nat.card_eq_fintype_card]
    apply digit_bound L (selected f _)
    intro x hx _ he
    apply detect b h x hx
    intro i
    by_cases u : a i ≤ b+B
    · have z : f i x = 0 := congrFun he ⟨i,mem_filter.mpr ⟨mem_univ _,u⟩⟩
      rw [z,ZMod.val_zero]
      exact dvd_zero _
    · exact (Nat.pow_dvd_pow 2 (Nat.lt_of_not_ge u)).trans (seen i x hx)
  · have e (i : Fin w) : a i ≤ b+B := (cap i).trans (le_of_not_gt h)
    simpa [e] using le b

end GraphCounts.BitLayer.Sparse
