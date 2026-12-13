import GraphCounts.FlatStack

/-! A quadratic bound on construction visits including every source path
in the direct compiler, up to and including the final output lookup. -/
namespace GraphCounts.FiniteDecoder
open Register Flat Mark.Joint Decode.Row

def directCode (D : FiniteDecoder) (n : ℕ) :=
  let q := Flat.compile (D.tree n) Fin.val ()
  (q.1.pack,q.2)

theorem direct_eq (D : FiniteDecoder) (n : ℕ) : (D.directCode n).1 = D.emit n := by
  simp only [directCode,Flat.compile_eq,tree_code,emit,program]

def pathCap (l : ℕ) := (26*l+2) + l*(2*(1+(26*l+2))) + (1+(26*l+2))

theorem pathCap_poly : NatPolynomial pathCap := by
  have a := ((NatPolynomial.const 26).mul .var).add (.const 2)
  have b := (NatPolynomial.const 1).add a
  exact (a.add (NatPolynomial.var.mul ((NatPolynomial.const 2).mul b))).add b

theorem direct_bound (D : FiniteDecoder) (n : ℕ) :
    (D.directCode n).2 ≤ pathCap (D.emit n).length := by
  let t := D.tree n
  let v := initial (Fin.val : Fin (D.width.eval n) → ℕ)
  have h : Depth v 1 := fun _ => le_rfl
  have a := visits t Flat.empty h le_rfl
  have b := depth t Flat.empty h ()
  have e : t.code.gates ≤ (D.emit n).length := by
    rw [emit,program,Stack.program_length,← tree_code]
    exact (Nat.le_succ _).trans (Code.lower_size _ _ _)
  have s := (D.tree_size n).trans (Nat.add_le_add_right (Nat.mul_le_mul_left 26 e) 2)
  have w := Nat.add_le_add_left s 1
  exact Nat.add_le_add (a.trans (Nat.add_le_add s
    (Nat.mul_le_mul e (Nat.mul_le_mul_left 2 w)))) (b.trans w)

end GraphCounts.FiniteDecoder

namespace GraphCounts.UnaryVerifier
open Mark.Joint FiniteDecoder Decode.Row
variable {A Q : Type} [Fintype A] [Fintype Q] (V : UnaryVerifier A Q)

theorem direct_compiler_profile :
    ∃ (D : FiniteDecoder) (P : ℕ → ℕ), D.width.eval = V.queries ∧ NatPolynomial P ∧
      ∀ n, Stack.execute (D.directCode n).1 (D.feed a n) = (V.witnesses n).bits ∧
        (D.directCode n).2 + ((D.generate n).2 + (V.screening n + (V.setupCharge n +
          (D.directCode n).1.length + (D.program n).work (D.feed a n)))) ≤ P n := by
  obtain ⟨D,P,e,hP,g⟩ := V.generated_profile
  refine ⟨D,_,e,(pathCap_poly.comp hP).add hP,?_⟩
  intro n
  have t := g n
  rw [generate_eq] at t
  rw [FiniteDecoder.direct_eq]
  have l : (D.emit n).length ≤ P n := by omega
  exact ⟨t.1,Nat.add_le_add ((D.direct_bound n).trans (poly_mono pathCap_poly l)) t.2⟩

end GraphCounts.UnaryVerifier
