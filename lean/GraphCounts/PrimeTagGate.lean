import GraphCounts.PrimeMaskedLower

/-! Lift any rational contraction through the truncated weight
algebra. Tags above n are discarded rather than wrapped around. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


variable {w n : ℕ}

def placeTag (n w s : ℕ) : Wire w →ₗ[ℚ] Wire ((n+1)*w) where
  toFun x i := if (finProdFinEquiv.symm i : Fin (n+1) × Fin w).1.val = s then
    x (finProdFinEquiv.symm i : Fin (n+1) × Fin w).2 else 0
  map_add' := by intros; funext i; simp only [Pi.add_apply]; split <;> simp
  map_smul' := by intros; funext i; simp only [Pi.smul_apply]; split <;> simp

def readTag (w : ℕ) (i : Fin (n+1)) : Wire ((n+1)*w) →ₗ[ℚ] Wire w where
  toFun x j := x (finProdFinEquiv (i,j))
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem tag_at (i : Fin (n+1)) (s : ℕ) (x : Wire w) :
    readTag w i (placeTag n w s x) = if i.val = s then x else 0 := by
  funext j
  simp only [readTag,placeTag,LinearMap.coe_mk,AddHom.coe_mk,Equiv.symm_apply_apply]
  split <;> rfl

theorem tag_overflow {s : ℕ} (h : n < s) (x : Wire w) : placeTag n w s x = 0 := by
  funext i
  have a := (finProdFinEquiv.symm i : Fin (n+1) × Fin w).1.isLt
  simp only [placeTag,LinearMap.coe_mk,AddHom.coe_mk,Pi.zero_apply,if_neg (show (finProdFinEquiv.symm i : Fin (n+1) × Fin w).1.val ≠ s by omega)]

def taggedGate (n : ℕ) (F : Wire w →ₗ[ℚ] Wire w →ₗ[ℚ] Wire w) :
    Wire ((n+1)*w) →ₗ[ℚ] Wire ((n+1)*w) →ₗ[ℚ] Wire ((n+1)*w) :=
  LinearMap.mk₂ ℚ (fun x y => ∑ i : Fin (n+1), ∑ j : Fin (n+1),
    placeTag n w (i.val+j.val) (F (readTag w i x) (readTag w j y)))
    (by intros; simp only [map_add,LinearMap.add_apply,sum_add_distrib])
    (by intros; simp only [map_smul,LinearMap.smul_apply,Finset.smul_sum])
    (by intros; simp only [map_add,sum_add_distrib])
    (by intros; simp only [map_smul,Finset.smul_sum])

theorem tagged_gate (n s t : ℕ) (F : Wire w →ₗ[ℚ] Wire w →ₗ[ℚ] Wire w) (x y : Wire w) :
    taggedGate n F (placeTag n w s x) (placeTag n w t y) =
      placeTag n w (s+t) (F x y) := by
  by_cases a : n < s
  · rw [tag_overflow a,map_zero,LinearMap.zero_apply,tag_overflow (by omega)]
  by_cases b : n < t
  · rw [tag_overflow b,map_zero,tag_overflow (by omega)]
  let u : Fin (n+1) := ⟨s,by omega⟩
  let v : Fin (n+1) := ⟨t,by omega⟩
  change (∑ i : Fin (n+1), ∑ j : Fin (n+1),
    placeTag n w (i.val+j.val) (F (readTag w i (placeTag n w s x))
      (readTag w j (placeTag n w t y)))) = _
  rw [sum_eq_single u]
  · rw [sum_eq_single v]
    · simp [tag_at,u,v]
    · intro j _ z
      have h : j.val ≠ t := fun e => z (Fin.ext e)
      simp [tag_at,h]
    · simp
  · intro i _ z
    have h : i.val ≠ s := fun e => z (Fin.ext e)
    simp [tag_at,h]
  · simp

end
end GraphCounts.BitLayer.OnePass.Cut
