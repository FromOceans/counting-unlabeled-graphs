import GraphCounts.FixedVectors

/-! Enumerate the symmetric target box using one independent entry for
each unordered pair, including diagonal pairs. -/
namespace GraphCounts.While.Params
open Decode Decode.Row Finset
variable {k r : ℕ}

def upper (i j : Fin k) : Cell k := ⟨(min i j,max i j),min_le_max⟩

theorem upper_swap (i j : Fin k) : upper i j = upper j i := by
  simp [upper,min_comm,max_comm]

abbrev Fields (k r : ℕ) := Fin k → Fin (r+1)
abbrev Triangle (k r : ℕ) := Cell k → Fin (r*r+1)

def packBox (s c f : Fields k r) (w : Triangle k r) : Box k r :=
  ⟨(s,c,f,fun i j => w (upper i j)),fun i j => congrArg w (upper_swap i j)⟩

def boxEquiv (k r : ℕ) :
    Fields k r × Fields k r × Fields k r × Triangle k r ≃ Box k r where
  toFun b := packBox b.1 b.2.1 b.2.2.1 b.2.2.2
  invFun b := (b.val.1,b.val.2.1,b.val.2.2.1,fun i => b.val.2.2.2 i.val.1 i.val.2)
  left_inv := by
    intro b
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
    funext i
    have e : upper i.val.1 i.val.2 = i :=
      Subtype.ext (Prod.ext (min_eq_left i.property) (max_eq_right i.property))
    exact congrArg b.2.2.2 e
  right_inv := by
    intro b
    refine Subtype.ext (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_)))
    funext i j
    change b.val.2.2.2 (min i j) (max i j) = b.val.2.2.2 i j
    rcases le_total i j with h|h
    · rw [min_eq_left h,max_eq_right h]
    · rw [min_eq_right h,max_eq_left h,b.property j i]

theorem box_sum (F : Box k r → ℕ) :
    (∑ b, F b) = ∑ s : Fields k r, ∑ c : Fields k r, ∑ f : Fields k r,
      ∑ w : Triangle k r, F (packBox s c f w) := by
  rw [← (boxEquiv k r).sum_comp F]
  simp only [Fintype.sum_prod_type]
  rfl

end GraphCounts.While.Params
