import GraphCounts.PrimeSmallLeak

/-! Uniform absolute approximation of the exact weight indicator.
The missing moment leaves exactly n evaluation points. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


variable {n d : ℕ} {L : List ℕ}

def TestsWithin {s : ℕ} (n : ℕ) (ε : ℚ) (f : Fin s → ℕ → ℕ → ℚ) :=
  ∀ L : List ℕ, OnMenu n L → |productValue f n L - (if n = L.sum then 1 else 0)| ≤ ε

def restWeight (n : ℕ) (L : List ℕ) :=
  ∑ i ∈ Icc 1 n, if i = 1 then 0 else L.count i * i

theorem rest_split (p : 0 < n) (h : OnMenu n L) :
    L.count 1 + restWeight n L = L.sum := by
  have a : L.count 1 = ∑ i ∈ Icc 1 n, if i = 1 then L.count i * i else 0 := by
    rw [sum_ite_eq',if_pos (mem_Icc.mpr ⟨le_rfl,p⟩),mul_one]
  rw [a,restWeight,← sum_add_distrib,← menu_mass h]
  apply sum_congr rfl
  intro i _
  split <;> simp

theorem rest_gap (n : ℕ) (L : List ℕ) : restWeight n L ≠ 1 := by
  intro h
  let f := fun i => if i = 1 then 0 else L.count i*i
  have a : ∑ i ∈ Icc 1 n, f i = 0 := by
    apply sum_eq_zero
    intro i w
    have z := single_le_sum (f := f) (fun _ _ => Nat.zero_le _) w
    change f i ≤ restWeight n L at z
    have v := (mem_Icc.mp w).1
    by_cases b : i = 1
    · simp [f,b]
    by_cases c : L.count i = 0
    · simp [f,c]
    have := Nat.le_mul_of_pos_left i (show 0 < L.count i by omega)
    simp only [f,if_neg b] at z
    omega
  exact zero_ne_one (a.symm.trans h)

def borderFactor (d : ℕ) (δ : ℚ) (j : Fin (d+1)) (i k : ℕ) : ℚ :=
  if k*i ≤ d+1 then
    δ^(k*i) * (if i = 1 then missingDual d k j / δ^(d+1) else 1) *
      samplePoint j ^ (if i = 1 then 0 else k*i)
  else 0

theorem border_value (δ : ℚ) (p : OnMenu (d+1) L)
    (b : ∀ i ∈ Icc 1 (d+1), L.count i*i ≤ d+1) :
    productValue (borderFactor d δ) (d+1) L =
      δ^L.sum/δ^(d+1) * onetail d (L.count 1) (restWeight (d+1) L) := by
  rw [productValue,onetail,mul_sum]
  apply sum_congr rfl
  intro j _
  unfold borderFactor
  rw [prod_ite_of_true b,prod_mul_distrib,prod_mul_distrib,prod_ite_eq',
    if_pos (mem_Icc.mpr ⟨le_rfl,Nat.succ_pos d⟩),prod_pow_eq_pow_sum,
    prod_pow_eq_pow_sum,menu_mass p,restWeight]
  ring

theorem border_upper (v : 0 < n) {ε : ℚ} (a : 0 < ε) :
    ∃ f : Fin n → ℕ → ℕ → ℚ, TestsWithin n ε f := by
  cases n with
  | zero => omega
  | succ d =>
    obtain ⟨δ,_,h⟩ := leak_scale d a
    refine ⟨borderFactor d δ,?_⟩
    intro L p
    by_cases b : ∀ i ∈ Icc 1 (d+1), L.count i*i ≤ d+1
    · have u := sum_le_card_nsmul (Icc 1 (d+1)) (fun i => L.count i*i) (d+1) b
      rw [menu_mass p,Nat.card_Icc,smul_eq_mul,Nat.add_sub_cancel,← sq] at u
      have y := rest_split v p
      have k := h (L.count 1) _ (rest_gap (d+1) L) (y.le.trans u)
      rw [y] at k
      rwa [border_value δ p b]
    · obtain ⟨i,y,z⟩ := not_forall₂.mp b
      have t := single_le_sum (f := fun j => L.count j*j) (fun _ _ => Nat.zero_le _) y
      rw [menu_mass p] at t
      have k : d+1 < L.sum := lt_of_not_ge z |>.trans_le t
      have eq : productValue (borderFactor d δ) (d+1) L = 0 :=
        sum_eq_zero fun _ _ => prod_eq_zero y (if_neg z)
      simpa [eq,k.ne] using a.le

end
end GraphCounts.BitLayer.OnePass.Cut
