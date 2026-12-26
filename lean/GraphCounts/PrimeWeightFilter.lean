import GraphCounts.PrimePositiveExact
import Mathlib.LinearAlgebra.Lagrange

/-! A rational product expansion of the exact weight test, on
unbounded multiplicities. Each coordinate first rejects local overflow. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


open Polynomial
variable {n : ℕ} {L : List ℕ}

def samplePoint {d : ℕ} (k : Fin d) : ℚ := k.val

def sampleCoeff (n : ℕ) (k : Fin (n^2+1)) : ℚ :=
  (Lagrange.basis univ samplePoint k).coeff n

theorem moment_test {s : ℕ} (b : s ≤ n^2) :
    ∑ k : Fin (n^2+1), sampleCoeff n k * samplePoint k ^ s = if n = s then 1 else 0 := by
  have i : Set.InjOn (@samplePoint (n^2+1)) (↑(univ : Finset (Fin (n^2+1)))) := by
    intro x _ y _ h
    unfold samplePoint at h
    exact Fin.ext (by exact_mod_cast h)
  have a := Lagrange.eq_interpolate (f := (X : ℚ[X])^s) i (by
    rw [degree_X_pow,card_univ,Fintype.card_fin]
    exact_mod_cast Nat.lt_succ_of_le b)
  rw [Lagrange.interpolate_apply] at a
  have y := congrArg (lcoeff ℚ n) a
  rw [map_sum] at y
  simp only [lcoeff_apply,coeff_X_pow,coeff_C_mul,eval_pow,eval_X] at y
  rw [y]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem menu_mass (p : OnMenu n L) : ∑ i ∈ Icc 1 n, L.count i * i = L.sum := by
  have h : Supported (Icc 1 n).toList L := fun i w =>
    ⟨(p i w).1,mem_toList.mpr (mem_Icc.mpr (p i w))⟩
  rw [← tag_sum (nodup_toList _) h]
  rw [Finset.sum_map_toList]

def weightFactor (n : ℕ) (j : Fin (n^2+1)) (i k : ℕ) : ℚ :=
  if k*i ≤ n then (if i = 1 then sampleCoeff n j else 1) * samplePoint j ^ (k*i) else 0

theorem weight_test (a : 0 < n) (p : OnMenu n L) :
    productValue (weightFactor n) n L = if n = L.sum then 1 else 0 := by
  unfold productValue weightFactor
  by_cases b : ∀ i ∈ Icc 1 n, L.count i * i ≤ n
  · have u := sum_le_card_nsmul (Icc 1 n) (fun i => L.count i*i) n b
    rw [menu_mass p,Nat.card_Icc,smul_eq_mul,Nat.add_sub_cancel,← sq] at u
    rw [← moment_test u]
    apply sum_congr rfl
    intro j _
    rw [prod_ite_of_true b,prod_mul_distrib,prod_ite_eq',if_pos (mem_Icc.mpr ⟨le_rfl,a⟩),
      prod_pow_eq_pow_sum,menu_mass p]
  · obtain ⟨i,h,v⟩ := not_forall₂.mp b
    have k := single_le_sum (f := fun i => L.count i*i) (fun _ _ => Nat.zero_le _) h
    rw [menu_mass p] at k
    change L.count i*i ≤ L.sum at k
    rw [if_neg (by omega : n ≠ L.sum)]
    exact sum_eq_zero fun _ _ => prod_eq_zero h (if_neg v)

end
end GraphCounts.BitLayer.OnePass.Cut
