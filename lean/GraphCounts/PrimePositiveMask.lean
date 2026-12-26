import GraphCounts.PrimeTagTree

/-! With exact support and nonnegative factors a nonzero product
term can meet at most one partition of n, at any accuracy. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


def OnMenu (n : ℕ) (L : List ℕ) := ∀ i ∈ L, 0 < i ∧ i ≤ n

def MaskedProducts {s : ℕ} (n e : ℕ) (f : Fin s → ℕ → ℕ → ℚ) :=
  ∀ L : List ℕ, OnMenu n L → Near e (tensor n L []) (productValue f n L)

def Live {s : ℕ} (f : Fin s → ℕ → ℕ → ℚ) (n : ℕ) (j : Fin s) (L : List ℕ) :=
  ∀ i ∈ Icc 1 n, 0 < f j i (L.count i)

variable {n e s : ℕ} {f : Fin s → ℕ → ℕ → ℚ} {L K : List ℕ} {j : Fin s}

theorem menu_of_sum (p : ∀ i ∈ L, 0 < i) (a : L.sum = n) : OnMenu n L :=
  fun i h => ⟨p i h,(List.le_sum_of_mem h).trans_eq a⟩

theorem menu_zero (a : OnMenu n L) {i : ℕ} (h : i ∉ Icc 1 n) : L.count i = 0 :=
  List.count_eq_zero_of_not_mem (fun r => h (mem_Icc.mpr (a i r)))

theorem live_exists (r : MaskedProducts n e f) (v : ∀ j i c, 0 ≤ f j i c)
    (p : OnMenu n L) (a : L.sum = n) : ∃ j, Live f n j L := by
  have b := (r L p).1
  have t : 0 < tensor n L [] := by
    have := z_list_pos L (fun i h => (p i h).1)
    have := Nat.factorial_pos n
    simp only [tensor,List.append_nil,a,if_true]
    positivity
  have y := pos_of_mul_pos_right (t.trans_le b) (by positivity)
  by_contra! h
  apply y.ne'
  apply sum_eq_zero
  intro j _
  obtain ⟨i,w,z⟩ := not_forall₂.mp (h j)
  exact prod_eq_zero w (le_antisymm (not_lt.mp z) (v _ _ _))

theorem live_forces_weight (r : MaskedProducts n e f) (v : ∀ j i c, 0 ≤ f j i c)
    (p : OnMenu n L) (a : Live f n j L) : L.sum = n := by
  by_contra y
  have z : 0 < productValue f n L := by
    apply (prod_pos a).trans_le
    exact single_le_sum (f := fun k => ∏ i ∈ Icc 1 n, f k i (L.count i))
      (fun k _ => prod_nonneg fun _ _ => v _ _ _) (mem_univ j)
  have b := (r L p).2
  simp only [tensor,List.append_nil,if_neg y,mul_zero,abs_of_pos z] at b
  exact (not_le_of_gt z) b

theorem live_le (r : MaskedProducts n e f) (v : ∀ j i c, 0 ≤ f j i c)
    (p : OnMenu n L) (q : OnMenu n K) (a : Live f n j L) (b : Live f n j K) (i : ℕ) :
    K.count i ≤ L.count i := by
  by_contra! y
  have h : i ∈ Icc 1 n := by
    by_contra w
    rw [menu_zero q w] at y
    omega
  let m := K.count i-L.count i
  let R := L ++ List.replicate m i
  have g : OnMenu n R := by
    intro t ht
    rcases List.mem_append.mp ht with l|l
    · exact p t l
    · rw [(List.mem_replicate.mp l).2]; exact mem_Icc.mp h
  have z : Live f n j R := by
    intro t ht
    unfold R
    rw [List.count_append,List.count_replicate]
    by_cases l : i = t
    · subst t
      simpa [m,Nat.add_sub_of_le y.le] using b i ht
    · simpa [l] using a t ht
  have t := live_forces_weight r v g z
  unfold R at t
  rw [List.sum_append,live_forces_weight r v p a,List.sum_replicate_nat] at t
  have c := Nat.mul_pos (show 0 < m by unfold m; omega) (mem_Icc.mp h).1
  omega

end
end GraphCounts.BitLayer.OnePass.Cut
