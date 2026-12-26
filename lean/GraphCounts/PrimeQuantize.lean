import GraphCounts.PrimeDistortion

/-! Quantization of divisor counts with an exact totient budget.
For a list of total weight n the sum of all weighted coordinates is n. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section

open Extremal
variable {n q : ℕ} {L : List ℕ}

def phiCharge {n : ℕ} (p : Point n) := ∑ i, (i.val+1).totient * p i

def profileList (n : ℕ) (L : List ℕ) : Point n := fun i => mult (i.val+1) L

def phiBall (n b : ℕ) := (grid n b).filter (fun p => phiCharge p ≤ b)

theorem charge_exact (h : ∀ i ∈ L, 0 < i ∧ i ≤ n) :
    phiCharge (profileList n L) = L.sum := by
  induction L with
  | nil => simp [phiCharge,profileList,mult]
  | cons x L ih =>
    obtain ⟨⟨a,b⟩,c⟩ := List.forall_mem_cons.mp h
    have v := gram a b (y := x)
    rw [Nat.gcd_self,sum_range_succ',Nat.totient_zero,zero_mul,add_zero,sum_range] at v
    have y (i : ℕ) : mark i x * mark i x = mark i x := by unfold mark; split <;> simp
    simp only [y] at v
    have t (i : Fin n) : profileList n (x::L) i =
        mark (i.val+1) x + profileList n L i := rfl
    rw [List.sum_cons,← ih c]
    simp only [phiCharge,t,mul_add,sum_add_distrib,v]

theorem phiBall_iff {p : Point n} {b : ℕ} :
    p ∈ phiBall n b ↔ phiCharge p ≤ b := by
  refine ⟨fun v => (mem_filter.mp v).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  apply Fintype.mem_piFinset.mpr
  intro i
  apply mem_range.mpr
  apply Nat.lt_succ_of_le
  exact (Nat.le_mul_of_pos_left _ (Nat.totient_pos.mpr (Nat.succ_pos i.val))).trans
    ((single_le_sum (f := fun j : Fin n => (j.val+1).totient * p j)
      (fun j _ => Nat.zero_le _) (mem_univ i)).trans h)

def quantize (q : ℕ) (x : Point n) : Point n := fun i => x i / q

theorem quantize_mem (a : 0 < q) (x : Point n) (b : phiCharge x = n) :
    quantize q x ∈ phiBall n (n/q) := by
  rw [phiBall_iff,Nat.le_div_iff_mul_le a]
  apply le_trans _ b.le
  rw [phiCharge,sum_mul,phiCharge]
  apply sum_le_sum
  intro i _
  rw [mul_assoc]
  unfold quantize
  rw [mul_comm (x i / q)]
  exact Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)

theorem charge_square (h : ∀ i ∈ L, 0 < i ∧ i ≤ n) :
    (∑ i : Fin n, (i.val+1).totient * (profileList n L i * profileList n L i)) =
      2*energy L + oddCount L := by
  rw [energy_eq,← gram_list L L h,sum_range_succ',Nat.totient_zero,zero_mul,add_zero,sum_range]
  rfl

end
end GraphCounts.BitLayer.OnePass.Cut
