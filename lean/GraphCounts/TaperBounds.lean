import GraphCounts.FactoredCompleteness

/-! Precision as a function of the actual support. At support d+k
only about dk/2 significant bits are needed. Stage t finishes
coefficient t, whose support is d+1+t. -/
namespace GraphCounts.BitLayer.Taper
open Finset

def pad (d : ℕ) := (2*d).size - 1
def slope (d : ℕ) := (d+4)/2 + d.size
def extra (d : ℕ) := d.size*d + d + 1
def beginAt (d t : ℕ) := if t = 0 then 0 else extra d + slope d * t
def finish (d t : ℕ) := beginAt d (t+1) + pad d
def rounds (d t : ℕ) := finish d t - beginAt d t
def col (d i : ℕ) := d+1+i
noncomputable def value (d i : ℕ) := 2^pad d * Short.reduced d (col d i)

theorem pad_le (d : ℕ) : pad d ≤ d := by
  have e := Nat.size_le.mpr ((twice d).trans_lt
    (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self d)))
  unfold pad
  omega

theorem pad_shift {d n k : ℕ} (a : 0 < n) (b : k ≤ n) (c : n ≤ 2*d) :
    Factored.shift n k ≤ pad d := by
  have v := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (((Factored.shift_bound a b).trans c).trans_lt (Nat.lt_size_self _))
  unfold pad
  omega

theorem product_bound {x y z : ℕ} (h : x+y ≤ 2*z) : x*y ≤ z^2 := by
  nlinarith [Nat.pow_le_pow_left h 2,sq_nonneg (x-y : ℤ)]

theorem paired {n d : ℕ} (a : n ≤ 2*d) : n.factorial ≤ 2^(d.size*n) := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  have e := prod_range_reflect (fun j => j+1) n
  rw [← prod_range_add_one_eq_factorial]
  calc
    _ = ∏ j ∈ range n, (j+1)*(n-1-j+1) := by rw [prod_mul_distrib,e,pow_two]
    _ ≤ ∏ _ ∈ range n, (2^d.size)^2 := by
      apply prod_le_prod'
      intro i hi
      have h : (i+1)+(n-1-i+1) ≤ 2*(2^d.size) := by
        have := Nat.lt_size_self d
        have := mem_range.mp hi
        omega
      exact product_bound h
    _ = _ := by rw [prod_const,card_range,← pow_mul,← pow_mul,← pow_mul]; ring_nf

theorem orbit {d k : ℕ} (p : PermN (d+k)) (a : deficit p = d) (hd : 1 ≤ d) :
    E p + (d+k)*d ≤ (d+k).choose 2 + skip d + (d+4)/2*k + d := by
  have e := (estimates (d+k) (by omega)).far p
  rw [a] at e
  have h : d+3 ≤ 2*((d+4)/2) := by omega
  unfold skip
  nlinarith only [e,two_choose (d+k),two_choose (d+1),Nat.mul_le_mul_right k h]

theorem column_bound {d k : ℕ} (b : k ≤ d) (hd : 1 ≤ d) :
    Short.reduced d (d+k) < 2^(extra d + slope d*k) := by
  let S := (stratum (d+k) d).filter (fun p => moved p = univ)
  have u : S.card ≤ 2^(d.size*(d+k)) := by
    have e := S.card_le_univ
    rw [Fintype.card_perm,Fintype.card_fin] at e
    exact e.trans (paired (by omega))
  have v : coeff d (d+k) ≤ 2^(d.size*(d+k)) * 2^(skip d + (d+4)/2*k + d) := by
    apply le_trans (b := ∑ _p ∈ S, 2^(skip d + (d+4)/2*k + d))
    · apply sum_le_sum
      intro p hp
      have g := (mem_filter.mp (mem_filter.mp hp).1).2
      have := orbit p g hd
      rw [normWeight,g]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    · rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ u
  rw [← Short.factor,← pow_add] at v
  apply Nat.lt_of_mul_lt_mul_left (a := 2^skip d)
  rw [← pow_add]
  apply v.trans_lt
  apply Nat.pow_lt_pow_right (by decide)
  unfold extra slope
  nlinarith

theorem value_bound {d i : ℕ} (b : i < d) : value d i < 2^finish d i := by
  rw [value,col,show d+1+i = d+(i+1) by omega,finish,beginAt,if_neg (Nat.succ_ne_zero _),
    Nat.add_comm _ (pad d),pow_add]
  exact Nat.mul_lt_mul_of_pos_left (column_bound b (by omega)) (Nat.two_pow_pos _)

theorem duration (d t : ℕ) :
    rounds d t = pad d + slope d + (if t = 0 then extra d else 0) ∧
    beginAt d t + rounds d t = finish d t := by
  unfold rounds finish beginAt
  rw [Nat.mul_succ,if_neg (Nat.succ_ne_zero _)]
  by_cases e : t = 0
  · subst t; simp; omega
  · simp only [if_neg e]; omega

end GraphCounts.BitLayer.Taper
