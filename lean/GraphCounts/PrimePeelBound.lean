import GraphCounts.PrimeFreshBits

/-! Repeat simultaneous substitution. The last variable, length one,
is never removed. Its nonzero target entry needs at least one term. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


variable {s n r g e : ℕ} {S : Finset (Fin s)} {f : Fin s → ℕ → ℕ → ℚ}
    {a : Fin s → ℚ} {E : Finset ℕ}

theorem boundary_nonempty {J : Finset ℕ} (o : 1 ∈ J) (k : BoundaryData n f S a J) :
    1 ≤ S.card := by
  let L := List.replicate n 1
  have h : L.sum = n := by simp [L]
  have y : ∀ i ∈ L, i ∈ J := fun i w => (List.mem_replicate.mp w).2 ▸ o
  have b := (k L y h.ge).mpr h
  by_contra! c
  have z := card_eq_zero.mp (show S.card = 0 by omega)
  simp [sepSum,z] at b

theorem peel_blocks (p : 0 < n) (v : 0 < r) (o : 1 ∉ E)
    (b : r*(2*(E.card+2*r*g)+2)+2^r ≤ n)
    (k : BoundaryData n f S a (Icc 1 n \ E)) :
    1 + g*2^r ≤ S.card := by
  induction g generalizing E S a with
  | zero =>
    simpa using boundary_nonempty (mem_sdiff.mpr ⟨mem_Icc.mpr ⟨le_rfl,p⟩,o⟩) k
  | succ g ih =>
    have w : r*(2*E.card+2)+2^r ≤ n := by
      apply le_trans _ b
      exact Nat.add_le_add_right (Nat.mul_le_mul_left r (by omega)) _
    obtain ⟨D,h,t,y,⟨B⟩⟩ := fresh_block v w
    have one : 1 ∈ (Icc 1 n \ E) \ D :=
      mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_Icc.mpr ⟨le_rfl,p⟩,o⟩,t⟩
    obtain ⟨T,c,u,x⟩ := remove_group h one B k
    have eq : (Icc 1 n \ E) \ D = Icc 1 n \ (E ∪ D) := by ext; simp; tauto
    rw [eq] at x
    have m : r*(2*((E ∪ D).card+2*r*g)+2)+2^r ≤ n := by
      apply le_trans _ b
      apply Nat.add_le_add_right
      apply Nat.mul_le_mul_left
      have := card_union_le E D
      rw [Nat.mul_succ]
      omega
    have z := ih (by simp [o,t]) m x
    rw [Nat.succ_mul]
    omega

theorem boundary_blocks (x : BoundaryData n f univ (fun _ => 1) (Icc 1 n)) (v : 0 < r)
    (b : r*(4*r*g+2)+2^r ≤ n) : 1 + g*2^r ≤ s := by
  have p : 0 < n := lt_of_lt_of_le (by positivity) b
  have y := peel_blocks (f := f) (E := ∅) (S := univ) (g := g) (a := fun _ => 1)
    p v (by simp) (by simp only [card_empty,zero_add]; convert b using 1; ring)
    (by simpa using x)
  simpa using y

theorem support_blocks (h : MaskedProducts n e f) (v : 0 < r)
    (b : r*(4*r*g+2)+2^r ≤ n) : 1 + g*2^r ≤ s :=
  boundary_blocks (masked_boundary h) v b

end
end GraphCounts.BitLayer.OnePass.Cut
