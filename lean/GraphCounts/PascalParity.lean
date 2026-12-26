import GraphCounts.TaperCompleteness

/-! A triangular parity system. At orders congruent to support i
modulo a sufficiently large power of two the diagonal is odd and
all entries to its right are even. -/
namespace GraphCounts.BitLayer.Triangle
open Finset
open Taper (col evaluate)

theorem inner_even {a k : ℕ} (b : 0 < k) (c : k < 2^a) :
    (2^a).choose k % 2 = 0 := by
  by_contra h
  have v : Nat.Coprime (2^a) ((2^a).choose k) :=
    (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega))).pow_left _
  have g : 2^a ∣ (2^a).choose k * k := by
    have e := Nat.succ_mul_choose_eq (2^a-1) (k-1)
    rw [show Nat.succ ((2:ℕ)^a-1) = (2:ℕ)^a from Nat.sub_add_cancel (Nat.two_pow_pos a),
      show (k-1).succ = k by omega] at e
    exact ⟨_,e.symm⟩
  exact (not_le_of_gt c) (Nat.le_of_dvd b (v.dvd_of_dvd_mul_left g))

theorem periodic {a k : ℕ} (b : k < 2^a) (n : ℕ) :
    (n+2^a).choose k ≡ n.choose k [MOD 2] := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [Nat.ModEq]
    | succ k =>
      rw [zero_add,Nat.choose_eq_zero_of_lt (Nat.succ_pos k)]
      exact inner_even (Nat.succ_pos _) b
  | succ n ih =>
    cases k with
    | zero => simp [Nat.ModEq]
    | succ k =>
      rw [Nat.succ_add,Nat.choose_succ_succ,Nat.choose_succ_succ]
      exact (ih (by omega)).add (ih b)

theorem translate {a k : ℕ} (b : k < 2^a) (n t : ℕ) :
    (n+t*2^a).choose k ≡ n.choose k [MOD 2] := by
  induction t with
  | zero => simp [Nat.ModEq]
  | succ t ih =>
    rw [Nat.succ_mul,← add_assoc]
    exact (periodic b _).trans ih

def stride (d : ℕ) := 2^(2*d).size

theorem parity {d i : ℕ} (b : i < d) (t : ℕ) :
    (col d i + t*stride d).choose (col d i) % 2 = 1 ∧
    ∀ j, i < j → j < d → (col d i + t*stride d).choose (col d j) % 2 = 0 := by
  have g (j : ℕ) (a : j < d) :
      (col d i + t*stride d).choose (col d j) % 2 = (col d i).choose (col d j) % 2 :=
    translate ((show col d j ≤ 2*d by unfold col; omega).trans_lt (Nat.lt_size_self _)) _ _
  constructor
  · rw [g i b,Nat.choose_self]
  · intro j u v
    rw [g j v,Nat.choose_eq_zero_of_lt (show col d i < col d j by unfold col; omega)]

def known (v : ℕ → ℕ) (i h j : ℕ) := v j % 2^(if j < i then h+1 else h)

theorem pivot {d i : ℕ} (b : i < d) (t h : ℕ) (v : ℕ → ℕ) :
    let N := col d i + t*stride d
    Factored.correct (bit (evaluate d N v) h) (bit (evaluate d N (known v i h)) h) ≡
      bit (v i) h [MOD 2] := by
  let N := col d i + t*stride d
  let z := fun j => if j = i then bit (v i) h else 0
  have e : ∑ j ∈ range d, z j = bit (v i) h := by simp [z,b]
  apply Taper.corrected_bit
  rw [evaluate,evaluate,← Nat.choose_eq_fast_choose,← e,mul_sum,← sum_add_distrib]
  apply sum_cong
  intro j hj
  by_cases u : j < i
  · rw [known,if_pos u,show z j = 0 from if_neg (ne_of_lt u),mul_zero,add_zero,← pow_succ]
    exact (Nat.mod_modEq _ _).symm.mul_left _
  rw [known,if_neg u]
  have s : N.choose (col d j) * bit (v j) h ≡ z j [MOD 2] := by
    obtain rfl|l := (le_of_not_gt u).eq_or_lt
    · rw [show z i = bit (v i) h from if_pos rfl]
      simpa only [one_mul] using
        (show N.choose (col d i) ≡ 1 [MOD 2] from (parity b t).1).mul_right (bit (v i) h)
    · rw [show z j = 0 from if_neg (ne_of_gt l)]
      simpa only [zero_mul] using
        (show N.choose (col d j) ≡ 0 [MOD 2] from (parity b t).2 j l hj).mul_right (bit (v j) h)
  apply Nat.ModEq.trans _ ((s.mul_left' (2^h)).add_left _)
  rw [Nat.mul_left_comm (2^h),← Nat.mul_add,join_bit,← pow_succ]
  exact (Nat.mod_modEq _ _).symm.mul_left _

end GraphCounts.BitLayer.Triangle
