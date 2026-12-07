import GraphCounts.Split

/-! Uniform integer budgets. The auxiliary t bounds the small parameters
and the bit lengths of the sample size and the number of vertices. -/
namespace GraphCounts.Mark
noncomputable section
open Finset Decode

structure Window (N C d S B H δ t : ℕ) : Prop where
  pos : 0 < d
  smallS : S ≤ t
  smallB : B ≤ t
  smallD : d ≤ t
  smallDB : d*B ≤ t
  smallDelta : δ ≤ t
  offsetHi : N ≤ d*C + δ
  offsetLo : d*C ≤ N + δ
  capacity : ∀ b ≤ B, sizeAt N C d b ≤ S
  widthC : C ≤ 2^t
  widthN : N+1 ≤ 2^t
  gap : 64*(t+1)^2 ≤ C
  threshold : 32*(H+δ+1) ≤ B

variable {N C d S B H δ t b h : ℕ}

theorem A_bound (n c : ℕ) : A n c ≤ n.factorial * 2^(n.choose 2) := by
  apply le_trans _ (Nat.mul_le_mul_left n.factorial (count_upper n))
  rw [burnside]
  exact sum_le_sum_of_subset (filter_subset _ _)

theorem T_bound (N C d b h : ℕ) :
    T N C d b h ≤ (sizeAt N C d b).factorial * 2^((sizeAt N C d b).choose 2) := by
  apply le_trans _ (A_bound (sizeAt N C d b) b)
  rw [A_types]
  exact sum_le_sum_of_subset ((filter_subset _ _).trans (filter_subset _ _))

theorem T_zero (N C d b h : ℕ) (hh : d*b < h) : T N C d b h = 0 := by
  apply sum_eq_zero
  intro R hR
  obtain ⟨hm,he⟩ := mem_filter.mp hR
  have hc := (mem_types.mp (mem_filter.mp hm).1).2.2
  rw [loss,Multiset.length_toList,hc] at he
  omega

theorem mul_bits {a b i j : ℕ} (ha : a ≤ 2^i) (hb : b ≤ 2^j) :
    a*b ≤ 2^(i+j) := by rw [pow_add]; exact Nat.mul_le_mul ha hb

theorem pow_bits {a b : ℕ} (ha : a ≤ 2^t) (hb : b ≤ t) : a^b ≤ 2^(t*t) := by
  rw [pow_mul]
  exact (Nat.pow_le_pow_left ha b).trans (Nat.pow_le_pow_right (by positivity) hb)

theorem fact_bits {a : ℕ} (ha : a ≤ t) : a.factorial ≤ 2^(t*t) :=
  (Nat.factorial_le_pow _).trans (pow_bits (ha.trans (Nat.lt_two_pow_self.le)) ha)

theorem choose_bits {a : ℕ} (ha : a ≤ t) : a.choose 2 ≤ t*t := by
  nlinarith [two_choose a,Nat.mul_le_mul ha ha]

theorem U_bits (hd : d*B ≤ t) (hb : B ≤ t) : U d B ≤ 2*(t*t) := by
  have h1 := Nat.mul_le_mul_left B (Nat.div_le_self d 2)
  have h2 := Nat.mul_le_mul_left d (choose_bits (le_refl B))
  unfold U
  nlinarith [Nat.mul_le_mul hd hb]

theorem W_bits (hs : S ≤ t) (hd : d*B ≤ t) (hb : B ≤ t) :
    W d S B ≤ 2^(3*(t*t)) := by
  have ha := mul_bits (fact_bits hs) (Nat.pow_le_pow_right (n := 2) (by decide) (U_bits hd hb))
  simpa only [W,show t*t + 2*(t*t) = 3*(t*t) by ring] using ha

theorem choose_sample (hc : C ≤ 2^t) (hb : b ≤ t) : C.choose b ≤ 2^(t*t) := by
  apply le_trans _ ((Nat.descFactorial_le_pow C b).trans (pow_bits hc hb))
  rw [Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)

theorem coefficient_bits (w : Window N C d S B H δ t) (hb : b ≤ B) (h : ℕ) :
    C.choose b * coef N C d S B h b ≤ 2^(9*(t*t)) := by
  by_cases hh : d*b < h
  · simp [coef,T_zero N C d b h hh]
  have hbt := hb.trans w.smallB
  have hst := (w.capacity b hb).trans w.smallS
  have hht : h ≤ t := (le_of_not_gt hh).trans ((Nat.mul_le_mul_left d hb).trans w.smallDB)
  have hf := (Nat.div_le_self S.factorial (sizeAt N C d b).factorial).trans (fact_bits w.smallS)
  have ha := mul_bits (fact_bits hbt) hf
  have hd := pow_bits (w.smallD.trans Nat.lt_two_pow_self.le) hbt
  have he : U d B - U d b + h*b ≤ 3*(t*t) := by
    have := U_bits w.smallDB w.smallB
    have := Nat.mul_le_mul hht hbt
    omega
  have hm := mul_bits (mul_bits ha hd) (Nat.pow_le_pow_right (n := 2) (by decide) he)
  have ht := (T_bound N C d b h).trans (mul_bits (fact_bits hst)
    (Nat.pow_le_pow_right (n := 2) (by decide) (choose_bits hst)))
  have hx := mul_bits (choose_sample w.widthC hbt) (mul_bits hm ht)
  unfold coef multiplier
  convert hx using 2; ring

theorem Q_fits (w : Window N C d S B H δ t) (h : ℕ) : Q N C d S B h C < 2^C := by
  have hh := sum_le_sum (s := range (B+1)) (fun b hb =>
    coefficient_bits w (show b ≤ B by have := mem_range.mp hb; omega) h)
  rw [sum_const,card_range,smul_eq_mul] at hh
  have hb : B+1 ≤ 2^t := by have := w.smallB; have : t < 2^t := Nat.lt_two_pow_self; omega
  exact lt_of_le_of_lt (hh.trans (mul_bits hb (le_refl _)))
    (Nat.pow_lt_pow_right (by decide) (by nlinarith [w.gap]))

end
end GraphCounts.Mark
