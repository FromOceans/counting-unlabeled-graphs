import GraphCounts.PreparedTargets

/-! The instrumented builder emits exactly the same bits as the original
decoder. Its counter covers the common correction and joint preparation. -/
namespace GraphCounts.FiniteDecoder
open Register Register.Code Decode.Row Arithmetic Mark.Joint

def assemble (D : FiniteDecoder) (n : ℕ) :=
  let m := D.steps.eval n
  let p := Filter.compile D.plan
  let check := fun s u => (p.run (Filter.environment 6 n (D.length.eval n) m s u).fast).ok
  let f := correctionRun D.plan.T (m+1)
  let q := buildTargets check (Tables.groupBudget (m+1) 6) f.data.val
  let code := prefixCode (D.width.eval n) (q.1.seq (finishCode (m+1)))
  ((Stack.lower Fin.val () code).pack,q.2+(cost f.data.log + f.extra))

theorem assemble_eq (D : FiniteDecoder) (n : ℕ) :
    (D.assemble n).1 = D.correctedBits n := by
  simp only [assemble,buildTargets_eq,correctedBits,corrected]

theorem assemble_bound (D : FiniteDecoder) :
    ∃ P, NatPolynomial P ∧ ∀ n, (D.assemble n).2 ≤ P n + D.correctionFee n := by
  obtain ⟨P,hP,g⟩ := buildTargets_bound (D.c+(6+6))
  refine ⟨_,hP.comp ((Tables.budget_poly 6).comp (D.steps.poly.add (.const 1))),?_⟩
  intro n
  simp only [assemble]
  exact Nat.add_le_add (g _ _ _) le_rfl

end GraphCounts.FiniteDecoder

namespace GraphCounts.UnaryVerifier
open Mark.Joint
variable {A Q : Type} [Fintype A] [Fintype Q] (V : UnaryVerifier A Q)

theorem prepared_profile :
    ∃ (D : FiniteDecoder) (P : ℕ → ℕ), D.width.eval = V.queries ∧ NatPolynomial P ∧
      ∀ n, Stack.execute (D.assemble n).1 (D.feed a n) = (V.witnesses n).bits ∧
        (D.assemble n).2 + (V.screening n + (V.setupCharge n + (D.assemble n).1.length +
          (D.program n).work (D.feed a n))) ≤ P n := by
  obtain ⟨D,P,e,hP,g⟩ := V.correction_profile
  obtain ⟨Q,hQ,q⟩ := D.assemble_bound
  refine ⟨D,_,e,hQ.add hP,?_⟩
  intro n
  rw [FiniteDecoder.assemble_eq]
  refine ⟨(g n).1,(Nat.add_le_add (q n) le_rfl).trans ?_⟩
  rw [add_assoc]
  exact Nat.add_le_add le_rfl (g n).2

end GraphCounts.UnaryVerifier
