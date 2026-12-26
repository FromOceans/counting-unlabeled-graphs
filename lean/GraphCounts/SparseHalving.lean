import GraphCounts.SparseKernel

namespace GraphCounts.BitLayer.Sparse
variable {G H I : Type} [AddCommGroup G] [AddCommGroup H]
  [DecidableEq I] [DecidableEq H] {g : I → G} {f : G →+ H} {p : I}

/-- Each element of the old subgroup has a unique representative in one
of two cosets. No finiteness or freeness of the generator list is needed. -/
theorem halving (a : Pivot g f p) :
    Nat.card (span g) = Nat.card (span (step g f p)) * 2 := by
  let K := span (step g f p)
  let m : K × Bool → span g := fun z =>
    ⟨z.1.val + if z.2 then g p else 0, (span g).add_mem
      (step_le _ _ _ z.1.property) (by split; exact generated _ _; exact (span g).zero_mem)⟩
  have hm : Function.Bijective m := by
    constructor
    · rintro ⟨x,b⟩ ⟨y,c⟩ h
      have e := congrArg Subtype.val h
      change x.val + (if b then g p else 0) = y.val + (if c then g p else 0) at e
      have ef := congrArg f e
      rw [map_add,map_add,AddMonoidHom.mem_ker.mp (step_zero a x.property),
          AddMonoidHom.mem_ker.mp (step_zero a y.property),zero_add,zero_add] at ef
      have bc : b = c := by
        cases b <;> cases c <;> simp_all only [Bool.false_eq_true, ↓reduceIte,
          map_zero, a.nz, Ne.symm a.nz]
      subst c
      exact Prod.ext (Subtype.ext (add_right_cancel e)) rfl
    · rintro ⟨x,h⟩
      rcases cosets g f p h with u|u
      · exact ⟨(⟨x,u⟩,false),Subtype.ext (add_zero x)⟩
      · exact ⟨(⟨x-g p,u⟩,true),Subtype.ext (sub_add_cancel _ _)⟩
  rw [← Nat.card_congr (Equiv.ofBijective m hm),Nat.card_prod,
    Nat.card_eq_fintype_card (α := Bool),Fintype.card_bool]

def correct (x v : G) (different : Bool) : G := if different then x + v else x

theorem correct_mem (a : Pivot g f p) {x y : G} (h : y-x ∈ span g)
    {b : Bool} (hb : b = true ↔ f y ≠ f x) :
    y - correct x (g p) b ∈ span (step g f p) := by
  rw [kernel a,correct]
  split
  · next he =>
    rw [← sub_sub]
    refine ⟨(span g).sub_mem h (generated _ _), AddMonoidHom.mem_ker.mpr ?_⟩
    rcases cosets g f p h with u|u
    · have e := AddMonoidHom.mem_ker.mp (step_zero a u)
      rw [map_sub,sub_eq_zero] at e
      exact (hb.mp he e).elim
    · exact AddMonoidHom.mem_ker.mp (step_zero a u)
  · next he =>
    exact ⟨h,AddMonoidHom.mem_ker.mpr (by rw [map_sub,sub_eq_zero]; exact not_ne_iff.mp (mt hb.mpr he))⟩

end GraphCounts.BitLayer.Sparse
