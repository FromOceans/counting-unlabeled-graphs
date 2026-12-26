import GraphCounts.PrimePeelBound

/-! Nearly quadratic signed product complexity forced by support
alone. No assumption on precision or on the values below weight n
is used by the substitution argument. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


variable {n s e : ℕ} {f : Fin s → ℕ → ℕ → ℚ}

theorem block_room (r : ℕ) (v : 10 ≤ r) : 16*r^2 ≤ 2^(r+1) := by
  induction r,v using Nat.le_induction with
  | base => decide
  | succ r h ih =>
    rw [pow_succ 2 (r+1)]
    nlinarith

theorem boundary_scale (a : 12 ≤ n.size) (h : BoundaryData n f univ (fun _ => 1) (Icc 1 n)) :
    n^2 ≤ 128*(n.size-2)^2*s := by
  let r := n.size-2
  let g := n/(16*r^2)
  have v : 10 ≤ r := by unfold r; omega
  have y : 2^(r+1) ≤ n := Nat.lt_size.mp (by unfold r; omega)
  have l : 16*r^2 ≤ n := (block_room r v).trans y
  have r0 : 0 < r := by omega
  have k : 0 < 16*r^2 := by positivity
  have c : 0 < g := Nat.div_pos l k
  have z : 16*r^2*g ≤ n := Nat.mul_div_le _ _
  have p : n ≤ 32*r^2*g := by
    apply (Nat.lt_mul_div_succ n k).le.trans
    change 16*r^2*(g+1) ≤ _
    nlinarith only [Nat.mul_le_mul_left (r^2) c]
  have b : r*(4*r*g+2)+2^r ≤ n := by
    rw [pow_succ] at y
    nlinarith
  have t := boundary_blocks h (by omega : 0 < r) b
  have m : n ≤ 4*2^r := by
    apply (Nat.lt_size_self n).le.trans
    rw [show n.size = 2+r by unfold r; omega,pow_add]
    exact le_rfl
  calc
    n^2 = n*n := sq n
    _ ≤ (32*r^2*g)*(4*2^r) := Nat.mul_le_mul p m
    _ = 128*r^2*(g*2^r) := by ring
    _ ≤ _ := Nat.mul_le_mul_left (128*r^2) (by omega)

theorem support_scale (a : 12 ≤ n.size) (h : MaskedProducts n e f) :
    n^2 ≤ 128*(n.size-2)^2*s :=
  boundary_scale a (masked_boundary h)

def TestsWeight (n : ℕ) (f : Fin s → ℕ → ℕ → ℚ) :=
  ∀ L : List ℕ, OnMenu n L → productValue f n L = if n = L.sum then 1 else 0

theorem weight_cost (a : 12 ≤ n.size) :
    TestsWeight n (weightFactor n) ∧
      ∀ {s : ℕ} (f : Fin s → ℕ → ℕ → ℚ), TestsWeight n f → n^2 ≤ 128*(n.size-2)^2*s := by
  have z : 2^11 ≤ n := Nat.lt_size.mp a
  refine ⟨fun _ => weight_test (by omega),?_⟩
  intro s f l
  apply boundary_scale (f := f) a
  intro L y _
  have p : OnMenu n L := fun i w => mem_Icc.mp (y i w)
  have eq : sepSum f univ (fun _ => 1) (Icc 1 n) L = productValue f n L := by
    simp [sepSum,localProd,productValue]
  rw [eq,l L p]
  by_cases v : n = L.sum <;> simp [v,eq_comm]

theorem signed_support_bounds :
    ∃ A B N : ℕ, 0 < A ∧ ∀ u n : ℕ, N ≤ u → u ≤ n →
      (∃ s ≤ 2^(B*u.sqrt)*(n^2+1), ∃ f : Fin s → ℕ → ℕ → ℚ, MaskedProducts n (n^2/u) f) ∧
      (∀ {s : ℕ} (f : Fin s → ℕ → ℕ → ℚ), MaskedProducts n (n^2/u) f →
        n*2^(u.sqrt/A) ≤ s ∧ n^2 ≤ 128*(n.size-2)^2*s) := by
  obtain ⟨A,B,N,p,l⟩ := signed_width
  refine ⟨A,B,max N (2^11),p,?_⟩
  intro u n v z
  obtain ⟨x,y⟩ := l u n (by omega) z
  exact ⟨x,fun g w => ⟨y g w,support_scale (Nat.lt_size.mpr (by omega : 2^11 ≤ n)) w⟩⟩

end
end GraphCounts.BitLayer.OnePass.Cut
