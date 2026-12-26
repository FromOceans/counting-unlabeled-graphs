import GraphCounts.PrimeCoinSelect

/-! The common-shift estimate for a finite mixture of translated walks.
The residual offset law may depend on the entire selection. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


open Real

variable {ι : Type} [DecidableEq ι] {S : Finset ι} {p : ι → ℝ}
variable {m h Δ : ℕ} {a : ℝ}

theorem layer_one (M c h n : ℕ) : coinLayer M c h n ≤ 1 := by
  unfold coinLayer
  split
  · simpa using coin_moment M ((n-c)/h) 0
  · norm_num

def shiftMix (S : Finset ι) (p : ι → ℝ) (B : Finset ℕ)
    (w : Finset ι → ℕ → ℝ) (h n : ℕ) :=
  ∑ T ∈ S.powerset, selection p S T *
    ∑ c ∈ B, w T c * coinLayer T.card c h n

theorem mixture_translate (u : 0 < a) (b : a ≤ 1/4) (g : 0 < h) (d : h ∣ Δ)
    (t : 2*(Δ:ℝ) ≤ a*m) (v : ∀ i ∈ S, 0 ≤ p i) (l : ∀ i ∈ S, p i ≤ 1)
    (B : Finset ℕ) (w : Finset ι → ℕ → ℝ)
    (x : ∀ T ∈ S.powerset, ∀ c ∈ B, 0 ≤ w T c)
    (y : ∀ T ∈ S.powerset, ∑ c ∈ B, w T c ≤ 1) (n : ℕ) :
    shiftMix S p B w h n ≤ exp (8*a*Δ) * shiftMix S p B w h (n-Δ) +
      exp (-(a^2)*m/8) + 2^m * exp (-(∑ i ∈ S, p i)/2) := by
  let R := exp (8*a*Δ)
  let E := exp (-(a^2)*m/8)
  have r0 : 0 < R := exp_pos _
  have e0 : 0 < E := exp_pos _
  have e (T : Finset ι) (c : ℕ) : coinLayer T.card c h n ≤
      R * coinLayer T.card c h (n-Δ) + (E + if T.card < m then 1 else 0) := by
    split
    next z =>
      apply (layer_one _ _ _ _).trans
      have := mul_nonneg r0.le (coin_layer_nonneg T.card c h (n-Δ))
      linarith
    next z =>
      have q : (m:ℝ) ≤ T.card := by exact_mod_cast le_of_not_gt z
      rw [add_zero]
      apply (coin_level_shift u b g d (t.trans (mul_le_mul_of_nonneg_left q u.le)) c n).trans
      exact add_le_add le_rfl (exp_le_exp.mpr (by
        linarith [mul_le_mul_of_nonneg_left q (sq_nonneg a)]))
  let F := fun T : Finset ι => fun z => ∑ c ∈ B, w T c * coinLayer T.card c h z
  have k (T) (q : T ∈ S.powerset) : F T n ≤
      R*F T (n-Δ) + E + (if T.card < m then 1 else 0) := by
    apply (sum_le_sum (s := B) (fun c z => mul_le_mul_of_nonneg_left (e T c) (x T q c z))).trans
    let D := E + if T.card < m then 1 else 0
    have m0 : 0 ≤ D := by unfold D; split <;> linarith
    have t' (c) : w T c * (R*coinLayer T.card c h (n-Δ) + D) =
        R*(w T c*coinLayer T.card c h (n-Δ)) + w T c*D := by ring
    change (∑ c ∈ B, w T c * (R * coinLayer T.card c h (n-Δ) + D)) ≤ _
    simp only [t',sum_add_distrib,← mul_sum,← sum_mul]
    rw [add_assoc]
    exact add_le_add le_rfl (mul_le_of_le_one_left m0 (y T q))
  have z := sum_le_sum (s := S.powerset)
    (fun T q => mul_le_mul_of_nonneg_left (k T q) (selection_pos v l q))
  have eq (T : Finset ι) : selection p S T * (R * F T (n-Δ)) =
      R*(selection p S T * F T (n-Δ)) := by ring
  simp only [mul_add,eq,sum_add_distrib,← mul_sum,← sum_mul,selection_total,one_mul,
    mul_ite,mul_one,mul_zero,← sum_filter] at z
  exact z.trans (add_le_add le_rfl (selection_tail m v l))

end
end GraphCounts.BitLayer.OnePass.Cut
