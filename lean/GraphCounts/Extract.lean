import GraphCounts.Layers

/-! Reading a full deficit layer from one graph count. -/
namespace GraphCounts
noncomputable section
open Finset

variable {n d : ℕ}

theorem small_tail_wide (h : Estimates n) (hd : 1 ≤ d) (hn : 64*(d+1)^2 ≤ n)
    (hu : n+1 ≤ 2^(5*(d+1))) :
    (∑ j ∈ range (n-d), weight n (d+1+j)) < 2 ^ cut n d := by
  let b := 5*(d+1)
  have hb : n+1 ≤ 2^b := hu
  have hcount : n-d < 2^b := by omega
  have bound (j : ℕ) : weight n (d+1+j) ≤ 2^(cut n d - b) := by
    apply exp_budget (b := b) h (by omega)
    intro p hp
    have hi := (mem_filter.mp hp).2
    have ha := h.near p
    have hc := h.far p
    rw [hi] at ha hc
    have hh := budget_arithmetic hd hn (show d < d+1+j by omega) ha hc
    unfold b
    omega
  have hm : b ≤ cut n d := by
    have h1 : 0 < n := by nlinarith
    have hh : n*(n-1) + n = n*n := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one, Nat.sub_add_cancel (by nlinarith)]
    unfold b cut
    rw [Nat.choose_two_right]
    have hh' : 2*(5*(d+1)+n*d) ≤ n*(n-1) := by
      nlinarith [Nat.mul_le_mul_left n (show 2*d+2 ≤ n by nlinarith)]
    omega
  calc
    _ ≤ ∑ _j ∈ range (n-d), (2 : ℕ)^(cut n d - b) :=
      sum_le_sum fun j _ => bound j
    _ = (n-d) * 2^(cut n d - b) := by rw [sum_const, card_range, smul_eq_mul]
    _ < 2^b * 2^(cut n d - b) :=
      Nat.mul_lt_mul_of_pos_right hcount (by positivity)
    _ = _ := by rw [← Nat.pow_add, Nat.add_sub_of_le hm]

theorem digit_fits_wide (h : Estimates n) (_hd : 1 ≤ d) (hn : 64*(d+1)^2 ≤ n)
    (hu : n+1 ≤ 2^(5*(d+1))) : digit n d < 2^n := by
  have hpos : 0 < n := by nlinarith
  apply lt_of_le_of_lt _ (Nat.pow_lt_pow_right (a := 2) (by decide)
    (show n-1 < n by omega))
  apply exp_budget (b := 5*(d+1)) h (by omega)
  intro p hp
  have ha := h.near p
  rw [(mem_filter.mp hp).2] at ha
  have he : E p - cut n d ≤ 2*d^2 + 2*d := by unfold cut; omega
  have hbudget : 2*d^2 + 2*d + 5*(d+1)*(2*d) < n := by nlinarith
  omega

theorem read_layer_wide (h : Estimates n) (hd : 1 ≤ d) (hn : 64*(d+1)^2 ≤ n)
    (hu : n+1 ≤ 2^(5*(d+1))) :
    (n.factorial * a n / 2 ^ cut n d) % 2^n = digit n d := by
  have hd' : d ≤ n := by nlinarith
  have hk : n*d ≤ n.choose 2 := by
    have h1 : 0 < n := by nlinarith
    rw [Nat.choose_two_right]
    have hs := Nat.mul_le_mul_left n (show 2*d ≤ n-1 by
      have : 2*d+1 ≤ n := by nlinarith
      omega)
    rw [← Nat.mul_assoc, Nat.mul_comm n 2, Nat.mul_assoc] at hs
    omega
  have hmul : 2 ^ (cut n d + n) ∣ ∑ i ∈ range d, weight n i := by
    apply dvd_sum
    intro i hi
    rw [layer_eq h]
    apply dvd_mul_of_dvd_left
    apply Nat.pow_dvd_pow
    have hle := Nat.mul_le_mul_left n (mem_range.mp hi : i+1 ≤ d)
    rw [Nat.mul_succ] at hle
    unfold cut
    omega
  obtain ⟨z,hz⟩ := hmul
  have ht := small_tail_wide h hd hn hu
  have hs : n.factorial * a n =
      2^cut n d * (2^n*z + digit n d) +
        ∑ j ∈ range (n-d), weight n (d+1+j) := by
    rw [grouped, show n+1 = (d+1)+(n-d) by omega, sum_range_add, sum_range_succ,
      hz, layer_eq h d, Nat.pow_add, Nat.mul_add (2^cut n d), Nat.mul_assoc]
  rw [hs, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt ht, add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt (digit_fits_wide h hd hn hu)]

theorem small_tail (h : Estimates n) (hd : 1 ≤ d) (hn : 64*(d+1)^2 ≤ n)
    (hu : n ≤ 64*(d+1)^2 + 2*d) :
    (∑ j ∈ range (n-d), weight n (d+1+j)) < 2 ^ cut n d :=
  small_tail_wide h hd hn (width_bound hd hu)

theorem digit_fits (h : Estimates n) (hd : 1 ≤ d) (hn : 64*(d+1)^2 ≤ n)
    (hu : n ≤ 64*(d+1)^2 + 2*d) : digit n d < 2^n :=
  digit_fits_wide h hd hn (width_bound hd hu)

theorem read_layer_of_estimates (h : Estimates n) (hd : 1 ≤ d) (hn : 64*(d+1)^2 ≤ n)
    (hu : n ≤ 64*(d+1)^2 + 2*d) :
    (n.factorial * a n / 2 ^ cut n d) % 2^n = digit n d :=
  read_layer_wide h hd hn (width_bound hd hu)

end
end GraphCounts
