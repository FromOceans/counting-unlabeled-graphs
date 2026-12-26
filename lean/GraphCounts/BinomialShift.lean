import GraphCounts.ShortCompleteness
import Mathlib.Data.Nat.Choose.Factorization

/-! Reading one bit of a multiple by a known binomial coefficient.
Strip the power of two and account for the carry of the odd factor
using only the lower bits recovered in previous rounds. -/
namespace GraphCounts.BitLayer.Factored
open Finset

def shift (n k : ℕ) :=
  ((range n.size).filter (fun j => 2^(j+1) ∣ Nat.fast_choose n k)).card

theorem shift_eq {n k : ℕ} (a : 0 < n) (b : k ≤ n) :
    shift n k = (n.choose k).factorization 2 := by
  have l : (n.choose k).factorization 2 < n.size :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      ((Nat.pow_factorization_choose_le a).trans_lt (Nat.lt_size_self _))
  unfold shift
  rw [← Nat.choose_eq_fast_choose]
  have e : (range n.size).filter (fun j => 2^(j+1) ∣ n.choose k) =
      range ((n.choose k).factorization 2) := by
    ext j
    simp only [mem_filter,mem_range,Nat.prime_two.pow_dvd_iff_le_factorization
      (Nat.choose_pos b).ne']
    omega
  rw [e,card_range]

theorem shift_bound {n k : ℕ} (a : 0 < n) (b : k ≤ n) :
    2^shift n k ≤ n := by
  rw [shift_eq a b]
  exact Nat.pow_factorization_choose_le a

theorem split_choose {n k : ℕ} (a : 0 < n) (b : k ≤ n) :
    ∃ u, n.choose k = 2^shift n k * u ∧ u % 2 = 1 := by
  rw [shift_eq a b]
  refine ⟨_,(Nat.ordProj_mul_ordCompl_eq_self _ _).symm,?_⟩
  have e := Nat.not_dvd_ordCompl Nat.prime_two (Nat.choose_pos b).ne'
  rw [Nat.dvd_iff_mod_eq_zero] at e
  omega

theorem solve_odd {u : ℕ} (h : u % 2 = 1) (r H : ℕ) :
    ∃ t, u*t ≡ r [MOD 2^H] := by
  let f : Fin (2^H) → Fin (2^H) := fun i => ⟨u*i.val % 2^H,Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  have c : Nat.Coprime (2^H) u :=
    (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr h)).pow_left H
  have a : Function.Injective f := by
    intro i j e
    have v : i.val ≡ j.val [MOD 2^H] :=
      Nat.ModEq.cancel_left_of_coprime c (show u*i.val ≡ u*j.val [MOD 2^H] from congrArg Fin.val e)
    exact Fin.ext (by simpa only [Nat.ModEq,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] using v)
  obtain ⟨i,g⟩ := Finite.surjective_of_injective a ⟨r % 2^H,Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  exact ⟨i.val,congrArg Fin.val g⟩

theorem solve_choose {n k d : ℕ} (a : 0 < n) (b : k ≤ n) (l : shift n k ≤ d) (r H : ℕ) :
    ∃ t, n.choose k * t ≡ 2^d * r [MOD 2^H] := by
  obtain ⟨u,e,g⟩ := split_choose a b
  obtain ⟨t,h⟩ := solve_odd g (2^(d-shift n k)*r) H
  refine ⟨t,?_⟩
  rw [e,Nat.mul_assoc]
  have w := h.mul_left (2^shift n k)
  rw [← Nat.mul_assoc _ _ r,← pow_add,Nat.add_sub_of_le l] at w
  exact w

def correct (observed predicted : ℕ) := (observed + predicted) % 2

theorem correct_bit {m s : ℕ} (u : ℕ) (e : m = 2^s*u) (b : u%2 = 1) (v h : ℕ) :
    correct (bit (m*v) (s+h)) (bit (m*(v%2^h)) (s+h)) = bit v h := by
  have a : u*v = u*(v%2^h) + 2^h*(u*(v/2^h)) := by
    calc
      _ = u*(v%2^h + 2^h*(v/2^h)) := by rw [Nat.mod_add_div]
      _ = _ := by ring
  unfold correct bit
  rw [e,pow_add,Nat.mul_assoc,Nat.mul_div_mul_left _ _ (Nat.two_pow_pos _),
    Nat.mul_assoc,Nat.mul_div_mul_left _ _ (Nat.two_pow_pos _),a,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos _)]
  have z := Nat.mul_mod u (v/2^h) 2
  rw [b,one_mul,Nat.mod_mod] at z
  omega

end GraphCounts.BitLayer.Factored
