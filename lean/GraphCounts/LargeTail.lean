import GraphCounts.LargeEnergy

namespace GraphCounts.Mark
noncomputable section
open Finset Decode
variable {N C d S B H δ t b : ℕ} {R : Shape}

theorem class_discount (hd : 0 < d) (hc : b ≤ C) (hR : R ∈ rest N C d b) :
    d^C*C.factorial * number (addBack d (C-b) R) ≤ N.factorial * (d^b*C^b) := by
  obtain ⟨hr,hn,hle⟩ := mem_filter.mp hR
  obtain ⟨hp,hs,_⟩ := mem_types.mp hr
  have he := number_z (positive_addBack hd hp (C-b))
  rw [z_addBack hn,addBack_sum,hs,Nat.add_sub_of_le hle,← mul_assoc] at he
  have ha := (Nat.le_mul_of_pos_right _ (z_pos hp)).trans_eq he
  have hd' : d^C = d^(C-b) * d^b := by rw [← pow_add,Nat.sub_add_cancel hc]
  calc
    _ = (number (addBack d (C-b) R) * (d^(C-b)*(C-b).factorial)) *
        (d^b*C.descFactorial b) := by
          rw [hd',← Nat.factorial_mul_descFactorial hc]; ring
    _ ≤ _ := Nat.mul_le_mul ha (Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _))

theorem type_discount (w : Window N C d S B H δ t) (hb : B < b) (hc : b ≤ C)
    (hR : R ∈ rest N C d b) :
    2^(t*b) * (scale C d S B H * wt (addBack d (C-b) R) * 2^(t+2)) ≤ divisor N C d := by
  let M := addBack d (C-b) R
  have ha : d^b ≤ 2^(t*b) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (w.smallD.trans Nat.lt_two_pow_self.le) _
  have hc' : C^b ≤ 2^(t*b) := by rw [pow_mul]; exact Nat.pow_le_pow_left w.widthC _
  have hw := W_bits w.smallS w.smallDB w.smallB
  have hg := large_energy w hb hc hR
  have he : W d S B * (d^b*C^b) * 2^(t*b) * 2^(H*C) * 2^energy M.toList * 2^(t+2)
      ≤ 2^U d C := by
    apply le_trans (mul_bits (mul_bits (mul_bits (mul_bits (mul_bits hw (mul_bits ha hc'))
      (le_refl _)) (le_refl _)) (le_refl _)) (le_refl _))
    apply Nat.pow_le_pow_right (by decide)
    unfold M
    omega
  unfold scale wt divisor
  calc
    _ = (d^C*C.factorial * number M) *
        (W d S B * 2^(t*b) * 2^(H*C) * 2^energy M.toList * 2^(t+2)) := by
          unfold M; ring
    _ ≤ (N.factorial * (d^b*C^b)) *
        (W d S B * 2^(t*b) * 2^(H*C) * 2^energy M.toList * 2^(t+2)) :=
          Nat.mul_le_mul_right _ (class_discount w.pos hc hR)
    _ = N.factorial * (W d S B * (d^b*C^b) * 2^(t*b) * 2^(H*C) * 2^energy M.toList *
        2^(t+2)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ he

theorem row_discount (w : Window N C d S B H δ t) (hb : B < b) (hc : b ≤ C) :
    scale C d S B H * row N C d b * 2^(t+2) ≤ divisor N C d := by
  have hcard : (rest N C d b).card ≤ 2^(t*b) := by
    rw [pow_mul]
    exact (rest_card _ _ _ _).trans (Nat.pow_le_pow_left w.widthN _)
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (t*b))
  unfold row
  rw [mul_sum,sum_mul,mul_sum]
  have ha := sum_le_sum (s := rest N C d b) (fun _ h => type_discount w hb hc h)
  rw [sum_const,smul_eq_mul] at ha
  exact ha.trans (Nat.mul_le_mul_right _ hcard)

theorem large_tail_bound (w : Window N C d S B H δ t) :
    2*largeTail N C d S B H < divisor N C d := by
  have ha := sum_le_sum (s := range (C-B)) (fun j hj =>
    row_discount w (show B < B+1+j by omega) (by have := mem_range.mp hj; omega))
  rw [← sum_mul,sum_const,card_range,smul_eq_mul] at ha
  have hh : 2*(C-B) < 2^(t+2) := by
    rw [pow_add]; have := w.widthC; have := Nat.two_pow_pos t; omega
  apply Nat.lt_of_mul_lt_mul_right (a := 2^(t+2))
  rw [mul_assoc]
  apply lt_of_le_of_lt (Nat.mul_le_mul_left 2 ha)
  rw [← mul_assoc,mul_comm (divisor N C d)]
  exact Nat.mul_lt_mul_of_pos_right hh (divisor_pos _ _ _)

end
end GraphCounts.Mark
