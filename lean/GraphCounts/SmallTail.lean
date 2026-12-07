import GraphCounts.Budget

namespace GraphCounts.Mark
noncomputable section
open Finset Decode
variable {N C d S B H δ t b h : ℕ}

theorem Window.le (w : Window N C d S B H δ t) : B ≤ C := by
  nlinarith [w.gap,w.smallB]

theorem divisor_pos (N C d : ℕ) : 0 < divisor N C d :=
  Nat.mul_pos (Nat.factorial_pos _) (Nat.two_pow_pos _)

theorem small_discount (w : Window N C d S B H δ t) (hb : b ≤ B) (hh : H < h) :
    term N C d S B H b h * 2^C ≤ divisor N C d * 2^(9*(t*t)) := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos (H*C))
  have he : C+H*C ≤ h*C := by nlinarith [Nat.mul_le_mul_right C (show H+1 ≤ h by omega)]
  rw [mul_assoc,← pow_add]
  apply le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) he))
  rw [scaled_term w.pos hb (hb.trans w.le) (w.capacity b hb)]
  have ht := Nat.mul_le_mul_left (2^(H*C)*divisor N C d) (coefficient_bits w hb h)
  exact ht.trans_eq (by ring)

theorem small_tail_bound (w : Window N C d S B H δ t) :
    2*smallTail N C d S B H < divisor N C d := by
  have hs : smallTail N C d S B H * 2^C ≤
      (B+1)*(d*B)*(divisor N C d * 2^(9*(t*t))) := by
    unfold smallTail
    rw [sum_mul,mul_assoc]
    calc
      _ ≤ ∑ _b ∈ range (B+1), d*B*(divisor N C d * 2^(9*(t*t))) := by
        apply sum_le_sum
        intro b hb
        rw [sum_mul]
        have hh := sum_le_sum (s := range (d*B)) (fun j _ =>
          small_discount w (show b ≤ B by have := mem_range.mp hb; omega)
            (show H < H+1+j by omega))
        rwa [sum_const,card_range,smul_eq_mul] at hh
      _ = _ := by rw [sum_const,card_range,smul_eq_mul]
  have ht : t < 2^t := Nat.lt_two_pow_self
  have h1 : B+1 ≤ 2^t := by have := w.smallB; omega
  have h2 : d*B ≤ 2^t := w.smallDB.trans ht.le
  have h3 : 2*((B+1)*(d*B))*2^(9*(t*t)) < 2^C := by
    have hh := mul_bits (mul_bits (show 2 ≤ 2^1 by decide) (mul_bits h1 h2))
      (le_refl (2^(9*(t*t))))
    exact lt_of_le_of_lt hh (Nat.pow_lt_pow_right (by decide) (by nlinarith [w.gap]))
  apply Nat.lt_of_mul_lt_mul_right (a := 2^C)
  rw [mul_assoc]
  apply lt_of_le_of_lt (Nat.mul_le_mul_left 2 hs)
  convert Nat.mul_lt_mul_of_pos_left h3 (divisor_pos N C d) using 1
  ring

end
end GraphCounts.Mark
