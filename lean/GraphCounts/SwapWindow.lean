import GraphCounts.SwapFloor

/-! Only a contiguous interval of columns can contribute an unknown
bit at a given stage. Completed columns lie to its left, and columns
whose known zero suffix covers the stage lie to its right. -/
namespace GraphCounts.BitLayer.Taper
open Finset

def zeros (d i : ℕ) := forced d i + (i+1)
def live (d t : ℕ) :=
  ((range (d-t)).filter (fun j => zeros d (t+j) < finish d t)).card

theorem zeros_mono (d : ℕ) : Monotone (zeros d) := by
  intro i j h
  unfold zeros forced
  exact Nat.add_le_add (Nat.choose_le_choose 2 (by omega)) (by omega)

theorem zeros_le {d i : ℕ} (a : i < d) : zeros d i ≤ slope d * (i+1) := by
  have h : forced d i ≤ (i+1).choose 2 := Nat.choose_le_choose 2 (by omega)
  have v : i+2 ≤ 2*slope d := by unfold slope; omega
  unfold zeros
  nlinarith only [h,two_choose (i+1),Nat.mul_le_mul_right (i+1) v]

theorem opens {d i : ℕ} (a : i < d) : zeros d i < finish d i := by
  have := zeros_le a
  rw [finish,beginAt,if_neg (Nat.succ_ne_zero _)]
  unfold extra
  omega

theorem live_le (d t : ℕ) : live d t ≤ d-t :=
  (card_filter_le _ _).trans_eq (card_range _)

theorem live_pos {d t : ℕ} (a : t < d) : 0 < live d t :=
  card_pos.mpr ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),opens a⟩⟩

theorem closed {d t j : ℕ} (a : live d t ≤ j) (b : j < d-t) :
    finish d t ≤ zeros d (t+j) := by
  by_contra! h
  have e : range (j+1) ⊆ (range (d-t)).filter (fun i => zeros d (t+i) < finish d t) := by
    intro i hi
    have := mem_range.mp hi
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),(zeros_mono d (by omega)).trans_lt h⟩
  exact (Nat.not_succ_le_self j) ((card_range _).symm.trans_le ((card_le_card e).trans a))

theorem quiet {d t h j : ℕ} (a : live d t ≤ j) (b : j < d-t) (c : h < finish d t) :
    delta d t h j = 0 := by
  have v := prec_le (show t+j < d by omega) (Nat.le_add_right _ _) h
  have u := closed a b
  have g : 2^(prec d t h (t+j)+1) ∣ value d (t+j) := by
    apply dvd_trans _ (value_dvd _ _)
    apply Nat.pow_dvd_pow
    unfold zeros at u
    omega
  rw [delta,← low_bit _ (Nat.lt_succ_self _),Nat.mod_eq_zero_of_dvd g]
  simp [bit]

theorem shorter_eval {d t h : ℕ} (a : t < d) (c : h < finish d t) (n : ℕ) :
    binEval (delta d t h) (d-t-1) n = binEval (delta d t h) (live d t-1) n := by
  have := live_pos a
  rw [binEval,binEval,show d-t-1+1 = d-t by omega,show live d t-1+1 = live d t by omega]
  symm
  apply sum_subset (range_mono (live_le d t))
  intro j hj ne
  rw [quiet (le_of_not_gt (fun v => ne (mem_range.mpr v))) (mem_range.mp hj) c,mul_zero]

end GraphCounts.BitLayer.Taper
