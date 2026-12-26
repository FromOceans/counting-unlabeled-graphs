import GraphCounts.TaperParity

/-! The invariant across passes and changes of support. Columns less
than t are exact. Later columns use the valuation for the current pivot. -/
namespace GraphCounts.BitLayer.Taper
open Finset Factored

def prec (d t h i : ℕ) := h + shift (col d i) (col d t)
noncomputable def cell (d t h i : ℕ) :=
  if i < t then value d i else value d i % 2^prec d t h i
noncomputable def delta (d t h j : ℕ) :=
  bit (value d (t+j)) (prec d t h (t+j))

def evaluate (d N : ℕ) (f : ℕ → ℕ) :=
  ∑ i ∈ range d, Nat.fast_choose N (col d i) * f i

theorem prec_le {d t i : ℕ} (b : i < d) (a : t ≤ i) (h : ℕ) :
    prec d t h i ≤ h + pad d := by
  apply Nat.add_le_add_left
  unfold col
  exact pad_shift (by omega) (by omega) (by omega)

theorem init {d i : ℕ} (b : i < d) : cell d 0 (beginAt d 0) i = 0 := by
  have e := prec_le b (Nat.zero_le i) (beginAt d 0)
  simp [beginAt] at e
  rw [cell,if_neg (by omega)]
  exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 e) _)

def trim (d t i x : ℕ) :=
  if i < t+1 then x else x % 2^prec d (t+1) (beginAt d (t+1)) i

theorem transfer {d t i : ℕ} (b : i < d) :
    trim d t i (cell d t (finish d t) i) = cell d (t+1) (beginAt d (t+1)) i := by
  unfold trim cell
  rcases lt_trichotomy i t with e|e|e
  · rw [if_pos e,if_pos (by omega)]
  · subst i
    rw [if_pos (by omega),if_neg (by omega),if_pos (by omega)]
    exact Nat.mod_eq_of_lt ((value_bound b).trans_le (Nat.pow_le_pow_right (by decide)
      (show finish d t ≤ prec d t (finish d t) t from Nat.le_add_right _ _)))
  · rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    apply Nat.mod_mod_of_dvd
    apply Nat.pow_dvd_pow
    exact (prec_le b e _).trans (show finish d t ≤ prec d t (finish d t) i from Nat.le_add_right _ _)

def update (d t h i x y : ℕ) := if i < t then x else x + 2^prec d t h i * y

theorem next_cell (d t h i : ℕ) :
    update d t h i (cell d t h i) (delta d t h (i-t) % 2) = cell d t (h+1) i := by
  by_cases u : i < t
  · simp [cell,update,u]
  rw [update,cell,cell,if_neg u,if_neg u,if_neg u,delta,Nat.add_sub_of_le (by omega),
    Nat.mod_eq_of_lt (show bit _ _ < 2 from Nat.mod_lt _ (by decide)),join_bit]
  rw [show prec d t (h+1) i = prec d t h i+1 by unfold prec; omega]

theorem forecast {d t N : ℕ} (a : t < d) (b : 2*d ≤ N) (h : ℕ) :
    let m := 2^(h+shift N (col d t))
    evaluate d N (value d) ≡ evaluate d N (cell d t h) +
      m * binEval (delta d t h) (d-t-1) (N-col d t) [MOD m*2] := by
  dsimp only
  have decomp (f : ℕ → ℕ) : evaluate d N f =
      (∑ i ∈ range t, N.choose (col d i)*f i) +
      ∑ j ∈ range (d-t), N.choose (col d (t+j))*f (t+j) := by
    unfold evaluate
    rw [← Nat.choose_eq_fast_choose,← sum_range_add,Nat.add_sub_of_le a.le]
  rw [decomp,decomp,add_assoc,binEval,show d-t-1+1 = d-t by omega,mul_sum,← sum_add_distrib]
  apply Nat.ModEq.add
  · apply sum_cong
    intro i hi
    rw [cell,if_pos hi]
  · apply sum_cong
    intro i hi
    rw [cell,if_neg (by omega),prec,delta,prec,show col d (t+i) = col d t+i by unfold col; omega]
    exact term (by unfold col; omega) (by unfold col; omega) _ _

end GraphCounts.BitLayer.Taper
