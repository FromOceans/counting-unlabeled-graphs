import GraphCounts.PrimeDirectSum

/-! Translation adds fixed lists to both sides of a cut. For a
complementary pair of weights the correction separates into two factors,
even when a translated length already has positive multiplicity. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


variable {P J L K A B : List ℕ} {m n : ℕ}

def Supported (P L : List ℕ) := ∀ i ∈ L, 0 < i ∧ i ∈ P

theorem Supported.append (a : Supported P A) (b : Supported P L) : Supported P (A++L) :=
  fun i w => (List.mem_append.mp w).elim (a i) (b i)

theorem Supported.pos (h : Supported P L) : 0 < z L :=
  z_list_pos L (fun i hi => (h i hi).1)

theorem split_value (d : P.Disjoint J) (l : Supported P L) (k : Supported J K)
    (s : L.sum + K.sum = n) :
    tensor n L K = (n.factorial:ℚ) * 2^energy L * 2^energy K * 2^G L K / (z L * (z K : ℚ)) := by
  have t : ∀ i ∈ L, i ∉ K := fun i h w => d (l i h).2 (k i w).2
  simp only [tensor,List.sum_append,s,if_true,energy_join,z_append t,Nat.cast_mul,pow_add,mul_assoc]

theorem shift_cross (A B L K : List ℕ) :
    G (A++L) (B++K) = G A B + G A K + G L B + G L K := by
  rw [G_append,G_symm A,G_symm L,G_append,G_append,G_symm B A,G_symm K A,G_symm B L,
    G_symm K L,add_assoc (G A B + G A K)]

def shiftRow (m n : ℕ) (A B L : List ℕ) : ℚ :=
  (m.factorial:ℚ) * 2^energy L * z (A++L) /
    ((n.factorial:ℚ) * 2^energy (A++L) * 2^G A B * 2^G L B * z L)

def shiftCol (A B K : List ℕ) : ℚ :=
  (2:ℚ)^energy K * z (B++K) / (2^energy (B++K) * 2^G A K * z K)

theorem shift_value (d : P.Disjoint J) (l : Supported P L) (k : Supported J K)
    (a : Supported P A) (b : Supported J B) (s : L.sum + K.sum = m)
    (y : m+A.sum+B.sum = n) :
    shiftRow m n A B L * shiftCol A B K * tensor n (A++L) (B++K) = tensor m L K := by
  have h : (A++L).sum + (B++K).sum = n := by simp only [List.sum_append]; omega
  rw [split_value d (a.append l) (b.append k) h,split_value d l k s,
    shiftRow,shiftCol,shift_cross]
  have u : (z (A++L) : ℚ) ≠ 0 := by exact_mod_cast (a.append l).pos.ne'
  have v : (z (B++K) : ℚ) ≠ 0 := by exact_mod_cast (b.append k).pos.ne'
  have r : (z L : ℚ) ≠ 0 := by exact_mod_cast l.pos.ne'
  have t : (z K : ℚ) ≠ 0 := by exact_mod_cast k.pos.ne'
  have f : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  simp only [pow_add]
  field_simp

end
end GraphCounts.BitLayer.OnePass.Cut
