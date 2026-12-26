import GraphCounts.PrimeWireUpper
import GraphCounts.PrimeOptimal

/-! Absorb the extra logarithmic factors in the charge and in
the number of vectors into a shift of the dyadic parameter. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


variable {D u h : ℕ}

def enlarged (D : ℕ) := D + 4*D.size
def wireIndex (D : ℕ) := doubleCap (enlarged D) + (2*D.size+4)
def wireBudget (u h : ℕ) := 8*(((2*u).size+1)*(2*(32*h*u)))

theorem cap_bits (a : 64 ≤ D.size) (b : u ≤ 2^(D+1)) :
    (2*u).size+1 ≤ 2^(D.size+1) ∧ heightCap (2*u) ≤ 2^(2*(D.size+1)) := by
  have s : (2*u).size ≤ D+3 := Nat.size_le.mpr (by
    rw [show D+3 = D+1+2 by omega,pow_add (2:ℕ) (D+1) 2]
    have : 0 < 2^D := by positivity
    omega)
  have v : (2*u).size+1 ≤ 2^(D.size+1) := by
    rw [pow_succ]
    have := Nat.lt_size_self D
    have := Nat.lt_size.mp (show 3 < D.size by omega)
    omega
  refine ⟨v,?_⟩
  rw [mul_comm 2 (D.size+1),pow_mul (2:ℕ) (D.size+1),sq]
  exact Nat.mul_le_mul (by omega) v

theorem budget_bits (a : 64 ≤ D.size) (b : u ≤ 2^(D+1)) (k : h ≤ heightCap (2*u)) :
    wireBudget u h ≤ 2^(enlarged D+1) := by
  obtain ⟨s,v⟩ := cap_bits a b
  apply (Nat.mul_le_mul_left 8 (Nat.mul_le_mul s
    (Nat.mul_le_mul_left 2 (Nat.mul_le_mul (Nat.mul_le_mul_left 32 (k.trans v)) b)))).trans
  calc
    _ = 2^(3+(D.size+1+(1+(5+2*(D.size+1)+(D+1))))) := by
      simp only [pow_add]; ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by unfold enlarged; omega)

theorem size_mono_wire {j k : ℕ} (a : j ≤ k) : j.size ≤ k.size :=
  Nat.size_le.mpr (a.trans_lt (Nat.lt_size_self k))

theorem enlarged_size (D : ℕ) : D.size ≤ (enlarged D).size :=
  size_mono_wire (Nat.le_add_right _ _)

theorem cap_absorbs (a : 64 ≤ D.size) :
    enlarged D + 2 ≤ 2^doubleCap (enlarged D) := by
  have v := enlarged_size D
  have w := Nat.lt_size_self (enlarged D)
  apply le_trans (b := 2^((enlarged D).size+1))
  · rw [pow_succ]
    have := Nat.lt_size.mp (show 1 < (enlarged D).size by omega)
    omega
  · apply Nat.pow_le_pow_right (by decide)
    unfold doubleCap
    omega

theorem packet_width (a : 64 ≤ D.size) (b : u ≤ 2^(D+1)) (k : h ≤ heightCap (2*u)) :
    packetCap (2*u) (32*h*u) (heightCap (2*u)) ≤ 2^(2^wireIndex D) := by
  let B := 2^(2^doubleCap (enlarged D))
  let m := wireBudget u h
  have f : 64 ≤ (enlarged D).size := a.trans (enlarged_size D)
  have s := cap_absorbs a
  have r : m ≤ 2^(enlarged D+1) := budget_bits a b k
  have j : m+1 ≤ B := by
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) s)
    rw [show enlarged D+2 = (enlarged D+1)+1 from rfl,pow_succ]
    have : 0 < 2^(enlarged D+1) := by positivity
    omega
  have p : principal m ≤ B*B :=
    (principal_lower m 0).trans (Nat.mul_le_mul j (max_le_iff.mp (double_cap_bound 0 f r)).1)
  have z : 4*(2*u)+1 ≤ B := by
    apply le_trans (b := 2^(D+1+4))
    · rw [pow_add]; have : 0 < 2^(D+1) := by positivity
      omega
    · apply Nat.pow_le_pow_right (by decide)
      apply le_trans _ s
      unfold enlarged
      omega
  have v := (cap_bits a b).2
  change (4*(2*u)+1)*principal m ^ heightCap (2*u) ≤ _
  apply (Nat.mul_le_mul z (Nat.pow_le_pow_left p _)).trans
  rw [← sq,← pow_mul,← pow_succ',wireIndex,pow_add (2:ℕ) (doubleCap _),pow_mul]
  apply Nat.pow_le_pow_right (by positivity)
  rw [show 2*D.size+4 = 2*(D.size+1)+2 by omega,pow_add]
  have : 0 < 2^(2*(D.size+1)) := by positivity
  omega

end
end GraphCounts.BitLayer.OnePass.Cut
