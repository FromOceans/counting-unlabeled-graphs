import GraphCounts.TaperBounds

/-! Give different columns different precisions. After removing the
known residues, parity of the next errors is a plain Pascal system.
No inverse of an even number is needed. -/
namespace GraphCounts.BitLayer.Taper
open Finset Factored

theorem align {N l i : ℕ} (a : 0 < l) (b : l+i ≤ N) (h : ℕ) :
    N.choose (l+i) * 2^(h+shift (l+i) l) ≡
      2^(h+shift N l) * (N-l).choose i [MOD 2^(h+shift N l)*2] := by
  obtain ⟨u,f,g⟩ := split_choose (show 0 < l+i by omega) (Nat.le_add_right _ _)
  obtain ⟨v,r,s⟩ := split_choose (show 0 < N by omega) (show l ≤ N by omega)
  have c : Nat.Coprime (2^(h+shift N l)*2) u := by
    rw [← pow_succ]
    exact (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr g)).pow_left _
  apply Nat.ModEq.cancel_left_of_coprime c
  have e := Nat.choose_mul b (Nat.le_add_right l i)
  rw [Nat.add_sub_cancel_left,f,r] at e
  have w : u * (N.choose (l+i) * 2^(h+shift (l+i) l)) =
      2^(h+shift N l) * (v * (N-l).choose i) := by
    rw [pow_add,pow_add]
    linear_combination 2^h * e
  rw [w,mul_left_comm u]
  apply Nat.ModEq.mul_left'
  exact Nat.ModEq.mul_right _ (show v ≡ u [MOD 2] from s.trans g.symm)

theorem term {N l i : ℕ} (a : 0 < l) (b : l+i ≤ N) (h z : ℕ) :
    let p := h+shift (l+i) l
    let m := 2^(h+shift N l)
    N.choose (l+i)*z ≡ N.choose (l+i)*(z%2^p) +
      m*((N-l).choose i*bit z p) [MOD m*2] := by
  dsimp only
  have w := (align a b h).mul_right (z/2^(h+shift (l+i) l))
  rw [Nat.mul_assoc (2^_)] at w
  have v := w.trans (((Nat.mod_modEq _ 2).symm.mul_left ((N-l).choose i)).mul_left' _)
  apply Nat.ModEq.trans _ (v.add_left _)
  rw [Nat.mul_assoc (N.choose _),← Nat.mul_add,Nat.mod_add_div]

theorem corrected_bit {total low m h : ℕ}
    (e : total ≡ low + 2^h*m [MOD 2^h*2]) :
    correct (bit total h) (bit low h) ≡ m [MOD 2] := by
  have t : bit total h = bit (low + 2^h*m) h := by
    rw [← low_bit _ (Nat.lt_succ_self h),← low_bit (low + _) (Nat.lt_succ_self h),
      pow_succ,show _ % (2^h*2) = _ from e]
  rw [t,correct,bit,bit,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _)]
  unfold Nat.ModEq
  omega

end GraphCounts.BitLayer.Taper
