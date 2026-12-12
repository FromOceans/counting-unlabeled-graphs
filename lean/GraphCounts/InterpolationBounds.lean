import GraphCounts.Budget
import Mathlib.Data.Nat.Size

/-! Bounds for the cached Newton decoder on arbitrary nonnegative samples.
Every difference and recovered coefficient is bounded by the maximum sample.
The row sums before truncated subtraction need a separate bound. -/
namespace GraphCounts.Newton
open Finset
variable {D x B : ℕ} {f : ℕ → ℕ}

def bounded (D B : ℕ) (f : ℕ → ℕ) := ∀ i ≤ D, f i ≤ 2^B

theorem differences (h : bounded (D+1) B f) :
    bounded D B (cacheRow (D+1) (delta f)) := by
  intro i hi
  rw [cacheRow_eq _ (by omega)]
  exact (Nat.sub_le _ _).trans (h (i+1) (by omega))

theorem coefficients (h : bounded D B f) : bounded D B (interpolate x D f) := by
  induction D generalizing f with
  | zero =>
    intro i _
    exact h 0 le_rfl
  | succ D ih =>
    intro i hi
    cases i with
    | zero =>
      rw [interpolate]
      exact (Nat.sub_le _ _).trans (h 0 (Nat.zero_le _))
    | succ j =>
      simp only [interpolate,cacheRow_eq _ (show j < D+1 by omega)]
      exact ih (differences h) j (by omega)

theorem factorial_product (k : ℕ) (hk : k ≤ x) :
    k.factorial * (x-k).factorial ≤ 2^(x*x+x*x) :=
  Mark.mul_bits (Mark.fact_bits hk) (Mark.fact_bits (Nat.sub_le _ _))

theorem choose (x k : ℕ) : fastChoose x k ≤ 2^(x*x) := by
  unfold fastChoose
  split
  · exact (Nat.div_le_self _ _).trans (Mark.fact_bits le_rfl)
  · exact Nat.zero_le _

def width (x D B : ℕ) := 2*(x*x) + B + (D+1) + 1

theorem sum_bound (h : bounded D B f) (idx : ℕ → ℕ) (S : Finset ℕ)
    (hs : S ⊆ range (D+1)) :
    (∑ j ∈ S, fastChoose x (idx j) * f j) ≤ 2^(D+1+(x*x+B)) := by
  have b (j) (hj : j ∈ S) : fastChoose x (idx j) * f j ≤ 2^(x*x+B) :=
    Mark.mul_bits (choose _ _) (h j (Nat.le_of_lt_succ (mem_range.mp (hs hj))))
  refine (sum_le_sum b).trans ?_
  rw [sum_const,smul_eq_mul,pow_add 2 (D+1) (x*x+B)]
  apply Nat.mul_le_mul_right
  exact (card_le_card hs).trans (by rw [card_range]; exact Nat.lt_two_pow_self.le)

theorem sum_bits (h : bounded D B f) (idx : ℕ → ℕ) (S : Finset ℕ)
    (hs : S ⊆ range (D+1)) :
    (∑ j ∈ S, fastChoose x (idx j) * f j).size ≤ width x D B := by
  apply Nat.size_le.mpr
  apply lt_of_le_of_lt (sum_bound h idx S hs)
  apply Nat.pow_lt_pow_right (by decide : 1 < 2)
  unfold width
  omega

theorem eval_bits (h : bounded D B f) (u v : ℕ) :
    (fastEval (interpolate u D f) D v).size ≤ width v D B :=
  sum_bits (coefficients h) id _ Subset.rfl

/-- The rows reached by successive cached differences. -/
inductive Reached (N : ℕ) (samples : ℕ → ℕ) : ℕ → (ℕ → ℕ) → Prop
  | initial : Reached N samples N samples
  | next {k : ℕ} {g : ℕ → ℕ} (prior : Reached N samples (k+1) g) :
      Reached N samples k (cacheRow (k+1) (delta g))

theorem reached_bound {k : ℕ} {g : ℕ → ℕ} (h : bounded D B f) (e : Reached D f k g) :
    k ≤ D ∧ bounded k B g := by
  induction e with
  | initial => exact ⟨le_rfl,h⟩
  | next _ ih => exact ⟨Nat.le_of_succ_le ih.1,differences ih.2⟩

theorem backsub_bits {k : ℕ} {g : ℕ → ℕ} (h : bounded D B f)
    (e : Reached D f (k+1) g) (S : Finset ℕ) (hs : S ⊆ range (k+1)) :
    (∑ j ∈ S, fastChoose x (j+1) *
      cacheRow (k+1) (interpolate x k (cacheRow (k+1) (delta g))) j).size ≤ width x D B := by
  obtain ⟨le,b⟩ := reached_bound h e
  have raw := coefficients (x := x) (differences b)
  have hc : bounded k B (cacheRow (k+1) (interpolate x k (cacheRow (k+1) (delta g)))) := by
    intro j hj
    rw [cacheRow_eq _ (by omega)]
    exact raw j hj
  exact (sum_bits (x := x) hc (fun j => j+1) S hs).trans (by unfold width; omega)



/-- Cost in unit row operations. Each lower row of length k requires k
differences, k cached coefficients, k products, k additions and one subtraction.
Factorial and division costs inside fastChoose are separate. -/
def rowOps : ℕ → ℕ
  | 0 => 0
  | k+1 => rowOps k + 4*(k+1) + 1

theorem rowOps_eq (k : ℕ) : rowOps k = 2*k*(k+1)+k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [rowOps,ih]; ring

theorem sample_bound (d : ℕ) (v : Fin (2*d+1) → ℕ)
    (hv : ∀ j, v j = a (query d j)) :
    bounded (2*d) (start d + 2*d) (samples d v) := by
  intro j hj
  rw [samples,cacheRow_eq _ (by omega),dif_pos (show j < 2*d+1 by omega)]
  by_cases e : d = 0
  · subst d
    have z : j = 0 := by omega
    subst j
    simp [hv,query,start,show a 0 ≤ 1 by simpa using count_upper 0]
  · rw [if_neg e]
    exact (Nat.mod_lt _ (by positivity)).le.trans
      (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left hj _))

theorem sample_numerator (n : ℕ) : n.factorial * a n ≤ 2^(n*n+n*n) :=
  Mark.mul_bits (Mark.fact_bits le_rfl) ((count_upper n).trans
    (Nat.pow_le_pow_right (by decide) (Mark.choose_bits le_rfl)))

theorem sample_shift (n d : ℕ) : 2^(cut n d) ≤ 2^(n*n) :=
  Nat.pow_le_pow_right (by decide) ((Nat.sub_le _ _).trans (Mark.choose_bits le_rfl))

theorem weight_numerator (n d : ℕ) (v : Fin (2*d+1) → ℕ)
    (hv : ∀ j, v j = a (query d j)) :
    fastEval (interpolate (start d) (2*d) (samples d v)) (2*d) n * 2^(n.choose 2) ≤
      2^(2*d+1+(n*n+(start d+2*d))+n*n) := by
  refine Mark.mul_bits ?_ (Nat.pow_le_pow_right (by decide) (Mark.choose_bits le_rfl))
  exact sum_bound (coefficients (sample_bound d v hv)) id _ Subset.rfl

end GraphCounts.Newton