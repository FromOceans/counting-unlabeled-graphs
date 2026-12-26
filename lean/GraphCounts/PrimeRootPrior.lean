import GraphCounts.PrimeRootPrice

/-! Local reference weights. Zero multiplicity is special. All
positive multiplicities share a square-root singularity. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


open Real

variable {a b α : ℝ} {x m : ℕ}

def prior (a b : ℝ) (m : ℕ) := if m = 0 then 1 else a/b * rootWeight b m

theorem prior_pos (p : 0 < a) (h : 0 < b) (m : ℕ) : 0 < prior a b m := by
  unfold prior rootWeight
  split
  · norm_num
  next l => positivity

theorem prior_tail (p : 0 < a) (h : 0 < b) (m : ℕ) :
    ∑ y ∈ Icc 1 m, prior a b y ≤ 4*a/b^2 := by
  have t (y) (w : y ∈ Icc 1 m) : prior a b y = a/b * rootWeight b y :=
    if_neg (Nat.ne_of_gt (mem_Icc.mp w).1)
  rw [sum_congr rfl t,← mul_sum]
  exact (mul_le_mul_of_nonneg_left (root_bound h m) (by positivity : 0 ≤ a/b)).trans_eq
    (by ring)

theorem prior_cost (p : 0 < a) (h : 0 < b) (q : 0 ≤ α) (z : α ≤ 1)
    (w : α = (a*b)^2) (m x : ℕ) :
    α * (∑ y ∈ (range (m+1)).erase x, prior a b y) ≤
      (exp (tiltPenalty a + 3*b^2*x) - 1) * prior a b x := by
  have l := prior_tail p h m
  have g : α * (4*a/b^2) = 4*a^3 := by rw [w]; field_simp
  have j : (range (m+1)).erase 0 = Icc 1 m := by
    ext y; simp only [mem_erase,mem_range,mem_Icc]; omega
  by_cases x0 : x = 0
  · subst x
    rw [j,show prior a b 0 = 1 from if_pos rfl,Nat.cast_zero,mul_zero,add_zero,mul_one]
    exact (mul_le_mul_of_nonneg_left l q).trans
      (by linarith [penalty_exp p,show 0 ≤ a^4 by positivity])
  have total : ∑ y ∈ (range (m+1)).erase x, prior a b y ≤ 1 + 4*a/b^2 := by
    apply le_trans (sum_le_sum_of_subset_of_nonneg (erase_subset x (range (m+1)))
      (fun i _ _ => (prior_pos p h i).le))
    rw [← sum_erase_add _ _ (show 0 ∈ range (m+1) by simp),j,
      show prior a b 0 = 1 from if_pos rfl]
    linarith
  let u := b*√(x:ℝ)
  have u0 : 0 < u := by unfold u; positivity
  have e : u^2 = b^2*x := by unfold u; rw [mul_pow,sq_sqrt (by positivity)]
  have ux : b ≤ u := by
    have t : 1 ≤ (x:ℝ) := by exact_mod_cast (show 1 ≤ x by omega)
    have y : 1 ≤ √(x:ℝ) := by simpa using sqrt_le_sqrt t
    exact le_mul_of_one_le_right h.le y
  have aa : α ≤ a*u := by
    have k : α ≤ a*b := by nlinarith [mul_nonneg p.le h.le]
    exact k.trans (mul_le_mul_of_nonneg_left ux p.le)
  have r : prior a b x = a/(u*(1+u^2)) := by
    rw [prior,if_neg x0,rootWeight,e]
    unfold u
    rw [div_mul_div_comm,mul_one,mul_assoc b]
  apply (mul_le_mul_of_nonneg_left total q).trans
  rw [mul_add,mul_one,g,r,← mul_div_assoc,mul_assoc (3:ℝ),← e]
  rw [le_div_iff₀ (by positivity)]
  have y := mul_le_mul_of_nonneg_right aa (by positivity : 0 ≤ u*(1+u^2))
  have t := mul_le_mul_of_nonneg_right (local_exp (u := u) p) p.le
  linarith only [y,t]

end
end GraphCounts.BitLayer.OnePass.Cut
