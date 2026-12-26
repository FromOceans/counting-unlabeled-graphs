import GraphCounts.PrimeCenterDual

/-! Factor-by-factor implementation of the centered moments. The same
finite constant bounds both the error and the absolute contributions. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


variable {d : ℕ} {L : List ℕ}

def centerFactor (d : ℕ) (δ : ℚ) (j : Fin (d+2)) (i k : ℕ) : ℚ :=
  if k*i ≤ d+2 then
    δ^(k*i) * (if i = 1 then centerRow d k j / δ^(d+2) else 1) *
      centerPoint d j ^ (if i = 1 then 0 else k*i)
  else 0

theorem center_local (δ : ℚ) (p : OnMenu (d+2) L)
    (b : ∀ i ∈ Icc 1 (d+2), L.count i*i ≤ d+2) (j : Fin (d+2)) :
    localProd (centerFactor d δ) (Icc 1 (d+2)) L j =
      δ^L.sum/δ^(d+2) * centerTerm d (L.count 1) (restWeight (d+2) L) j := by
  unfold localProd centerFactor centerTerm
  rw [prod_ite_of_true b,prod_mul_distrib,prod_mul_distrib,prod_ite_eq',
    if_pos (mem_Icc.mpr ⟨le_rfl,Nat.succ_pos _⟩),prod_pow_eq_pow_sum,
    prod_pow_eq_pow_sum,menu_mass p,restWeight]
  ring

def centerMass (d k s : ℕ) := ∑ j, |centerTerm d k s j|

def centerBound (d : ℕ) :=
  1 + ∑ k ∈ range ((d+2)^2+1), ∑ s ∈ range ((d+2)^2+1), centerMass d k s

theorem center_one (d : ℕ) : 1 ≤ centerBound d := by
  unfold centerBound centerMass
  exact le_add_of_nonneg_right (by positivity)

theorem center_mass_le (p : OnMenu (d+2) L)
    (b : ∀ i ∈ Icc 1 (d+2), L.count i*i ≤ d+2) :
    centerMass d (L.count 1) (restWeight (d+2) L) ≤ centerBound d := by
  have u := sum_le_card_nsmul (Icc 1 (d+2)) (fun i => L.count i*i) (d+2) b
  rw [menu_mass p,Nat.card_Icc,smul_eq_mul,Nat.add_sub_cancel,← sq] at u
  have e := rest_split (by omega) p
  have z (k s : ℕ) : 0 ≤ centerMass d k s := by unfold centerMass; positivity
  unfold centerBound
  refine le_trans ?_ (le_add_of_nonneg_left (by norm_num))
  refine le_trans ?_ (single_le_sum
    (f := fun k => ∑ s ∈ range ((d+2)^2+1), centerMass d k s)
    (fun k _ => sum_nonneg fun i _ => z k i)
    (mem_range.mpr (show L.count 1 < (d+2)^2+1 by omega)))
  exact single_le_sum (f := centerMass d _) (fun _ _ => z _ _) (mem_range.mpr (by omega))

theorem center_zero (δ : ℚ) (p : OnMenu (d+2) L)
    (b : ¬∀ i ∈ Icc 1 (d+2), L.count i*i ≤ d+2) :
    d+2 < L.sum ∧ productValue (centerFactor d δ) (d+2) L = 0 ∧
      contributions (centerFactor d δ) L = 0 := by
  obtain ⟨i,y,z⟩ := not_forall₂.mp b
  have t := single_le_sum (f := fun j => L.count j*j) (fun _ _ => Nat.zero_le _) y
  rw [menu_mass p] at t
  have eq (j : Fin (d+2)) : localProd (centerFactor d δ) (Icc 1 (d+2)) L j = 0 :=
    prod_eq_zero y (if_neg z)
  refine ⟨(lt_of_not_ge z).trans_le t, sum_eq_zero fun j _ => eq j, ?_⟩
  simp [contributions,eq]

end
end GraphCounts.BitLayer.OnePass.Cut
