import GraphCounts.Restore

/-! Convert the exact restoration identity to the radix used by the decoder.
All equations are in ℕ. -/
namespace GraphCounts.Mark
noncomputable section
open Finset Decode
variable {N C d B H S b h : ℕ}

def sizeAt (N C d b : ℕ) := N-d*(C-b)
def W (d S B : ℕ) := S.factorial * 2^U d B
def scale (C d S B H : ℕ) := W d S B * d^C * C.factorial * 2^(H*C)
def divisor (N C d : ℕ) := N.factorial * 2^U d C
def term (N C d S B H b h : ℕ) :=
  scale C d S B H * contribution N C d b h
def coef (N C d S B h b : ℕ) :=
  multiplier d S B (sizeAt N C d) h b * T N C d b h

theorem scale_transport (hd : 0 < d) (hb : b ≤ B) (hc : b ≤ C)
    (hs : sizeAt N C d b ≤ S) (h H u v : ℕ)
    (hte : u * den N C d b h = N.factorial * 2^U d C * v) :
    scale C d S B H * u * 2^(h*C) =
      2^(H*C) * divisor N C d * (C.choose b * (multiplier d S B (sizeAt N C d) h b * v)) := by
  let s := sizeAt N C d b
  let m := multiplier d S B (sizeAt N C d) h b
  have hm : C.choose b * m * s.factorial * 2^U d b =
      C.descFactorial b * S.factorial * 2^U d B * d^b * 2^(h*b) :=
    clear_multiplier hs hb C
  have hp : 2^(h*b)*2^(h*(C-b)) = 2^(h*C) := by
    rw [← Nat.pow_add,← mul_add,Nat.add_sub_of_le hc]
  have hq : d^b*d^(C-b) = d^C := by rw [← Nat.pow_add,Nat.add_sub_of_le hc]
  have hmul : C.choose b * m * den N C d b h = W d S B * d^C * C.factorial * 2^(h*C) := by
    change C.choose b * m * (s.factorial * (d^(C-b)*(C-b).factorial) *
      2^(U d b + h*(C-b))) = _
    rw [Nat.pow_add]
    calc
      _ = (C.choose b * m * s.factorial * 2^U d b) * d^(C-b) * (C-b).factorial *
        2^(h*(C-b)) := by ring
      _ = (S.factorial * 2^U d B) * (d^b*d^(C-b)) *
          ((C-b).factorial*C.descFactorial b) * (2^(h*b)*2^(h*(C-b))) := by rw [hm]; ring
      _ = _ := by rw [hp,hq,Nat.factorial_mul_descFactorial hc]; rfl
  apply Nat.eq_of_mul_eq_mul_right (den_pos N C d b h hd)
  change (W d S B * d^C * C.factorial * 2^(H*C) * u) *
    2^(h*C) * den N C d b h =
    2^(H*C) * (N.factorial * 2^U d C) * (C.choose b * (m * v)) * den N C d b h
  calc
    _ = (W d S B * d^C * C.factorial * 2^(h*C)) * 2^(H*C) *
        (u * den N C d b h) := by ring
    _ = _ := by rw [← hmul,hte]; ring

theorem scaled_term (hd : 0 < d) (hb : b ≤ B) (hc : b ≤ C)
    (hs : sizeAt N C d b ≤ S) (h H : ℕ) :
    term N C d S B H b h * 2^(h*C) =
      2^(H*C) * divisor N C d * (C.choose b * coef N C d S B h b) := by
  exact scale_transport hd hb hc hs h H _ _ (transport N C d b h hd hc)

theorem head_term (hd : 0 < d) (hb : b ≤ B) (hc : b ≤ C)
    (hs : sizeAt N C d b ≤ S) (hh : h ≤ H) :
    term N C d S B H b h =
      2^((H-h)*C) * (C.choose b * coef N C d S B h b) * divisor N C d := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos (h*C))
  have he : 2^((H-h)*C)*2^(h*C) = 2^(H*C) := by
    rw [← Nat.pow_add,← add_mul,Nat.sub_add_cancel hh]
  rw [scaled_term hd hb hc hs,← he]
  ring

theorem size_diagonal {n c : ℕ} (ha : b ≤ c) (hb : b ≤ C)
    (he : n + d*C = N + d*c) : sizeAt n c d b = sizeAt N C d b := by
  unfold sizeAt
  have := Nat.mul_le_mul_left d ha
  have := Nat.mul_le_mul_left d hb
  rw [Nat.mul_sub_left_distrib,Nat.mul_sub_left_distrib]
  omega

theorem coef_diagonal {n c : ℕ} (ha : b ≤ c) (hb : b ≤ C)
    (he : n + d*C = N + d*c) (S B h : ℕ) :
    coef n c d S B h b = coef N C d S B h b := by
  unfold coef multiplier
  rw [size_diagonal ha hb he,same_diagonal ha hb he]

end
end GraphCounts.Mark
