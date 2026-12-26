import GraphCounts.SparsePivot

namespace GraphCounts.BitLayer.Sparse
variable {G I : Type} [AddCommGroup G] [DecidableEq I] {t : ℕ}

def advance (is : List I) (g : I → G) (f : G →+ RingAt t) : I → G :=
  match pick is g f with
  | none => g
  | some (j,p) => step g (rowAt f j) p

def cost (is : List I) (g : I → G) (f : G →+ RingAt t) : ℕ :=
  if (pick is g f).isSome then 1 else 0

def readRow (is : List I) (g : I → G) (f : G →+ RingAt t)
    (z : RingAt t) (x : G) (reply : Fin t → ℕ) : G :=
  match pick is g f with
  | none => x
  | some (j,p) => answer j.val x (g p) (reduceAt j (f x + z)) (reply j)

theorem shrinks (is : List I) (g : I → G) (f : G →+ RingAt t) :
    span (advance is g f) ≤ span g := by
  unfold advance
  split
  · exact le_rfl
  · exact step_le _ _ _

variable {is : List I}

theorem advance_card (all : ∀ i, i ∈ is) (g : I → G) (f : G →+ RingAt t) :
    Nat.card (span g) = Nat.card (span (advance is g f)) * 2^cost is g f := by
  unfold advance cost
  cases e : pick is g f with
  | none => simp
  | some jp =>
    obtain ⟨j,p⟩ := jp
    simpa using halving (picked all e).1

theorem read_ok (all : ∀ i, i ∈ is) (g : I → G) (f : G →+ RingAt t)
    (z : RingAt t) {x y : G} (h : y-x ∈ span g) :
    y - readRow is g f z x (fun j => bit (f y + z).val j.val) ∈ span (advance is g f) := by
  unfold advance readRow
  cases e : pick is g f with
  | none => exact h
  | some jp =>
    obtain ⟨j,p⟩ := jp
    obtain ⟨a,b⟩ := picked all e
    have u := answer_mem a b (reduceAt j z) h
    change y - answer j.val x (g p) (reduceAt j (f x) + reduceAt j z)
      (bit (reduceAt j (f y) + reduceAt j z).val j.val) ∈ _ at u
    rw [← map_add,← map_add,reduce_val,low_bit _ (Nat.lt_succ_self _)] at u
    exact u

theorem clears (all : ∀ i, i ∈ is) (g : I → G) (f : G →+ RingAt t)
    {b : ℕ} (h : ∀ y ∈ span g, 2^b ∣ (f y).val) :
    ∀ y ∈ span (advance is g f), 2^(b+1) ∣ (f y).val := by
  unfold advance
  cases e : pick is g f with
  | none =>
    intro y hy
    rw [AddMonoidHom.mem_ker.mp (skip_zero all e hy),ZMod.val_zero]
    exact dvd_zero _
  | some jp =>
    obtain ⟨j,p⟩ := jp
    obtain ⟨a,_⟩ := picked all e
    have bj : b ≤ j.val := by
      by_contra! bad
      apply a.nz
      apply (ZMod.val_eq_zero _).mp
      change (reduceAt j (f (g p))).val = 0
      rw [reduce_val]
      exact Nat.mod_eq_zero_of_dvd ((Nat.pow_dvd_pow 2 bad).trans (h _ (generated g p)))
    intro y hy
    have u := AddMonoidHom.mem_ker.mp (step_zero a hy)
    change reduceAt j (f y) = 0 at u
    rw [← ZMod.val_eq_zero,reduce_val] at u
    exact (Nat.pow_dvd_pow 2 (Nat.succ_le_succ bj)).trans (Nat.dvd_of_mod_eq_zero u)

end GraphCounts.BitLayer.Sparse
