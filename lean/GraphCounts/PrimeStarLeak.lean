import GraphCounts.PrimeStarCorners

/-! The off-diagonal corners have distinct weights. At most one
contributes at any input. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


variable {n i : ℕ} {r : NNRat} {L : List ℕ}

def starError (r : NNRat) : ℚ := 1/((r:ℚ)+1)
def starMain (r : NNRat) : ℚ := r * starError r
def starTilt (n : ℕ) (r : NNRat) : ℚ := r/((n-1:ℕ):ℚ)

def starLeak (L : List ℕ) (r : NNRat) (i : StarIndex n) :=
  starError r * corner L i n 1 +
    starMain r * starTilt n r * corner L i (n-i.val) 0

theorem leak_place (u : OnMenu n L) (i : StarIndex n) (y : starLeak L r i ≠ 0) :
    L.sum = n+i.val ∨ L.sum = n-i.val := by
  by_cases a : corner L i n 1 = 0
  · have b : corner L i (n-i.val) 0 ≠ 0 := by
      intro e; simp [starLeak,a,e] at y
    right; simpa using corner_weight u i b
  · left; simpa using corner_weight u i a

theorem star_small (g : 2 ≤ n) (b : (r:ℚ)*r ≤ ((n-1:ℕ):ℚ)) :
    starMain r * starTilt n r ≤ starError r := by
  have t : 0 < ((n-1:ℕ):ℚ) := by exact_mod_cast (show 0 < n-1 by omega)
  have z : (r:ℚ)*r ≤ ((n-1:ℕ):ℚ) := b
  unfold starMain starTilt
  rw [← mul_div_assoc,div_le_iff₀ t,mul_comm (r:ℚ) (starError r),mul_assoc]
  exact mul_le_mul_of_nonneg_left z (by unfold starError; positivity)

theorem star_leak_total (u : OnMenu n L) (g : 2 ≤ n) (b : (r:ℚ)*r ≤ ((n-1:ℕ):ℚ)) :
    0 ≤ ∑ j : StarIndex n, starLeak L r j ∧
    (∑ j : StarIndex n, starLeak L r j) ≤ starError r := by
  have x : 0 ≤ starError r := by unfold starError; positivity
  have t : 0 ≤ starMain r * starTilt n r := by unfold starMain starTilt; positivity
  by_cases z : ∃ j : StarIndex n, starLeak L r j ≠ 0
  · obtain ⟨j,h⟩ := z
    have q := mem_Icc.mp j.property
    rw [Fintype.sum_eq_single j]
    · unfold starLeak
      rcases corner_cases L j n 1 with a|a <;>
        rcases corner_cases L j (n-j.val) 0 with e|e
      · simp [a,e,x]
      · simpa only [a,e,mul_zero,mul_one,zero_add] using And.intro t (star_small g b)
      · simp [a,e,x]
      · have l := corner_weight u j (a.trans_ne one_ne_zero)
        have m := corner_weight u j (e.trans_ne one_ne_zero)
        omega
    · intro i ne
      by_contra k
      have w := mem_Icc.mp i.property
      apply ne
      apply Subtype.ext
      have := leak_place u j h
      have := leak_place u i k
      omega
  · push_neg at z
    simp [z,x]

end
end GraphCounts.BitLayer.OnePass.Cut
