import GraphCounts.PrimeStrict

/-! The matrix with entries 2^G(L,R) is nonsingular on every
finite set of distinct multisets of positive integers. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode Extremal

def bases (d : ℕ) (i : Fin d) : ℚ := 2^(i.val+1).totient
noncomputable def counts (d : ℕ) (R : Histogram) : Point d :=
  fun i => mult (i.val+1) R.toList

def bounded (d : ℕ) (R : Histogram) :=
  ∀ i ∈ R.toList, 0 < i ∧ i ≤ d

theorem bases_pos (d : ℕ) (i : Fin d) : 1 < bases d i :=
  one_lt_pow₀ (by norm_num) (Nat.totient_pos.mpr (Nat.succ_pos i.val)).ne'

theorem counts_bound (d : ℕ) (R : Histogram) (i : Fin d) :
    counts d R i ≤ R.card := by
  have e (L : List ℕ) : mult (i.val+1) L ≤ L.length := by
    induction L with
    | nil => exact le_refl 0
    | cons x L ih =>
      change mark (i.val+1) x + mult (i.val+1) L ≤ L.length+1
      unfold mark
      split <;> omega
  simpa only [counts,Multiset.length_toList] using e R.toList

variable {d : ℕ} {R T : Histogram}

theorem counts_inj (h : bounded d R) (k : bounded d T) (e : counts d R = counts d T) :
    R = T := by
  rw [← Multiset.coe_toList R,← Multiset.coe_toList T,Multiset.coe_eq_coe]
  apply gcd_separates h k
  intro x hx
  obtain ⟨a,b⟩ := hx.elim (h _) (k _)
  rw [← gram_row a b,← gram_row a b]
  apply sum_congr rfl
  intro t ht
  cases t with
  | zero => simp
  | succ t =>
    have l : t < d := by have := mem_range.mp ht; omega
    have u : mult (t+1) R.toList = mult (t+1) T.toList := congrFun e ⟨t,l⟩
    rw [u]

theorem kernel_gcd (h : bounded d T) (R : Histogram) :
    kernel (bases d) (counts d R) (counts d T) = 2^G R.toList T.toList := by
  rw [← gram_list R.toList T.toList h,sum_range_succ',Nat.totient_zero,zero_mul,add_zero,
    sum_range,← prod_pow_eq_pow_sum]
  apply prod_congr rfl
  intro i _
  simp only [bases,counts,pow_mul]
  ring

theorem gram_rows (d : ℕ) (S : Finset Histogram) (h : ∀ R ∈ S, bounded d R)
    (c : Histogram → ℚ) (z : ∀ T ∈ S, (∑ R ∈ S, c R * 2^G R.toList T.toList) = 0) :
    ∀ R ∈ S, c R = 0 := by
  apply kernel_independent (x := counts d) (bases_pos d) (S.sup Multiset.card) _ _ c
  · intro T ht
    simp only [kernel_gcd (h T ht)]
    exact z T ht
  · intro R hr i
    exact (counts_bound d R i).trans (le_sup (f := Multiset.card) hr)
  · exact fun _ a _ b => counts_inj (h _ a) (h _ b)

end GraphCounts.BitLayer.OnePass.Cut
