import GraphCounts.SparseScan

/-! Consecutive binomial evaluations detect every coefficient, including
when only a sparse subset of columns is initially unknown. -/
namespace GraphCounts.BitLayer.Sparse
open Finset

abbrev Vec (D t : ℕ) := Fin (D+1) → RingAt t
variable {D t b : ℕ}

def liftVec (y : Vec D t) (i : ℕ) : ℕ :=
  if h : i < D+1 then (y ⟨i,h⟩).val else 0

def pascal (D t x : ℕ) : Vec D t →+ RingAt t where
  toFun y := ∑ i, (Nat.fast_choose x i.val : RingAt t) * y i
  map_zero' := by simp
  map_add' := by intros; simp [mul_add,sum_add_distrib]

theorem pascal_cast (x : ℕ) (y : Vec D t) :
    pascal D t x y = ↑(binEval (liftVec y) D x) := by
  rw [binEval,← Fin.sum_univ_eq_sum_range]
  change (∑ i, (Nat.fast_choose x i.val : RingAt t) * y i) = _
  rw [Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  rw [Nat.cast_mul,← Nat.choose_eq_fast_choose,liftVec,dif_pos i.isLt,ZMod.natCast_zmod_val]

def deep (b : ℕ) (y : Vec D t) := ∀ i, 2^b ∣ (y i).val

theorem eval_deep (x : ℕ) {y : Vec D t} (bt : b ≤ t) (h : deep b y) :
    2^b ∣ (pascal D t x y).val := by
  rw [pascal_cast,ZMod.val_natCast,Nat.dvd_mod_iff (Nat.pow_dvd_pow 2 bt)]
  apply Finset.dvd_sum
  intro i hi
  exact dvd_mul_of_dvd_right (by rw [liftVec,dif_pos (mem_range.mp hi)]; exact h _) _

theorem pascal_deep {x : ℕ} {y : Vec D t} (bt : b ≤ t)
    (h : ∀ j ≤ D, 2^b ∣ (pascal D t (x+j) y).val) : deep b y := by
  have hz (j : ℕ) (hj : j ≤ D) : 0 ≡ binEval (liftVec y) D (x+j) [MOD 2^b] := by
    have e := h j hj
    rw [pascal_cast,ZMod.val_natCast,Nat.dvd_mod_iff (Nat.pow_dvd_pow 2 bt)] at e
    exact (Nat.mod_eq_zero_of_dvd e).symm
  have hn (j : ℕ) (hj : j ≤ D) : 0 ≡ binEval (fun _ => 0) D (x+j) [MOD 2^b] := by
    simp [binEval,Nat.ModEq]
  intro i
  have u := recover_ok (f := fun _ => 0) (Nat.two_pow_pos _) hz i.val (Nat.le_of_lt_succ i.isLt)
  have v := recover_ok (f := fun _ => 0) (Nat.two_pow_pos _) hn i.val (Nat.le_of_lt_succ i.isLt)
  rw [v,liftVec,dif_pos i.isLt,Nat.zero_mod] at u
  exact Nat.dvd_of_mod_eq_zero u.symm

end GraphCounts.BitLayer.Sparse
