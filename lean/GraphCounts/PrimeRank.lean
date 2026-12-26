import GraphCounts.PrimeMinor
import Mathlib.LinearAlgebra.Matrix.Rank

/-! The full rank statement for the rational minor, with every
weight block present simultaneously. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section

def minor (n p : ℕ) : Matrix ↥(smoothBags n p (p+1)) ↥(smoothBags n p (p+1)) ℚ :=
  Matrix.of fun R T => tensor n (witness p R.val) (column n p T.val)

theorem minor_rank (n : ℕ) {p : ℕ} (g : Nat.Prime p) :
    (minor n p).rank = (smoothBags n p (p+1)).card := by
  classical
  rw [← Fintype.card_coe]
  apply LinearIndependent.rank_matrix
  rw [Fintype.linearIndependent_iff]
  intro f e R
  let S := smoothBags n p (p+1)
  let c : Histogram → ℚ := fun i => if h : i ∈ S then f ⟨i,h⟩ else 0
  have u : ∀ T ∈ S, (∑ i ∈ S, c i * tensor n (witness p i) (column n p T)) = 0 := by
    intro T hT
    have v := congrFun e (⟨T,hT⟩ : ↥S)
    rw [← sum_coe_sort]
    simp only [sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,Matrix.row_apply,
      minor,Matrix.of_apply] at v
    simpa only [c,dif_pos (Subtype.property _)] using v
  have x := tensor_rows g n c u R.val R.property
  simpa [c,S,R.property] using x

theorem rank_restrict {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (M : Matrix A B ℚ) (f : C → A) (h : D → B) :
    (M.submatrix f h).rank ≤ M.rank := by
  let W := M.submatrix f (Equiv.refl B)
  have u : W.rank ≤ M.rank := Matrix.rank_submatrix_le f (Equiv.refl B) M
  have v := Matrix.rank_submatrix_le h (Equiv.refl C) W.transpose
  rw [Matrix.rank_transpose] at v
  rw [← Matrix.rank_transpose]
  exact v.trans u

def available (n : ℕ) (I : List ℕ) := (range (n+1)).biUnion (OnePass.shapes I)
def flat (n : ℕ) (P J : List ℕ) : Matrix ↥(available n P) ↥(available n J) ℚ :=
  Matrix.of fun R T => tensor n R.val.toList T.val.toList

theorem available_iff {n : ℕ} {R : Histogram} {I : List ℕ} :
    R ∈ available n I ↔ R.sum ≤ n ∧ ∀ x ∈ R, 0 < x ∧ x ∈ I := by
  constructor
  · intro h
    obtain ⟨i,u,t⟩ := mem_biUnion.mp h
    obtain ⟨l,s,a⟩ := OnePass.member.mp t
    exact ⟨s.trans_le (Nat.le_of_lt_succ (mem_range.mp u)),fun x hx => ⟨l x hx,a x hx⟩⟩
  · rintro ⟨v,t⟩
    exact mem_biUnion.mpr ⟨R.sum,mem_range.mpr (by omega),
      OnePass.member.mpr ⟨fun x hx => (t x hx).1,rfl,fun x hx => (t x hx).2⟩⟩

theorem as_list (n : ℕ) (L K : List ℕ) :
    tensor n (L : Histogram).toList (K : Histogram).toList = tensor n L K := by
  have u : (L : Histogram).toList.Perm L := Multiset.coe_eq_coe.mp (Multiset.coe_toList _)
  have v : (K : Histogram).toList.Perm K := Multiset.coe_eq_coe.mp (Multiset.coe_toList _)
  have z := u.append v
  simp only [tensor,z.sum_eq,energy_perm z,z_perm z]

end
end GraphCounts.BitLayer.OnePass.Cut
