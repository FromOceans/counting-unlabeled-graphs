import GraphCounts.CorrectionCode

/-! Use interval products in the compiler. Charge the prime scans and the
arithmetic trace once per invocation, before constructing the target sum. -/
namespace GraphCounts.FiniteDecoder
open Register Register.Code Decode.Row Arithmetic Mark.Joint

def corrected (D : FiniteDecoder) (n : ℕ) :=
  let m := D.steps.eval n
  let p := Filter.compile D.plan
  let check := fun s u => (p.run (Filter.environment 6 n (D.length.eval n) m s u).fast).ok
  let a := targetsCode check (Tables.groupBudget (m+1) 6)
    (correctionRun D.plan.T (m+1)).data.val
  prefixCode (D.width.eval n) (a.seq (finishCode (m+1)))

theorem corrected_eq (D : FiniteDecoder) (n : ℕ) : D.corrected n = D.screened n := by
  unfold corrected screened
  simp only [correction_val]
  rfl

def correctedBits (D : FiniteDecoder) (n : ℕ) :=
  (Stack.lower Fin.val () (D.corrected n)).pack

theorem correctedBits_eq (D : FiniteDecoder) (n : ℕ) : D.correctedBits n = D.emit n := by
  rw [correctedBits,corrected_eq,← bitCode_eq]
  rfl

def correctionFee (D : FiniteDecoder) (n : ℕ) :=
  let f := correctionRun D.plan.T (D.steps.eval n+1)
  cost f.data.log + f.extra

theorem correction_bound (D : FiniteDecoder) : FeeBound id D.correctionFee := by
  have h := correction_ready D.plan.T
  obtain ⟨P,hP,g⟩ := h.ctrl
  obtain ⟨Q,hQ,u⟩ := h.scan
  refine ⟨_,(hP.add hQ).comp D.steps.majorant_poly,fun n => ?_⟩
  exact (Nat.add_le_add (g _).2 (u _)).trans
    (poly_mono (hP.add hQ) (D.steps.eval_le n))

end GraphCounts.FiniteDecoder

namespace GraphCounts.UnaryVerifier
open Mark.Joint
variable {A Q : Type} [Fintype A] [Fintype Q] (V : UnaryVerifier A Q)

theorem correction_profile :
    ∃ (D : FiniteDecoder) (P : ℕ → ℕ), D.width.eval = V.queries ∧ NatPolynomial P ∧
      ∀ n, Stack.execute (D.correctedBits n) (D.feed a n) = (V.witnesses n).bits ∧
        D.correctionFee n + (V.screening n + (V.setupCharge n + (D.correctedBits n).length +
          (D.program n).work (D.feed a n))) ≤ P n := by
  obtain ⟨D,P,e,hP,g⟩ := V.screening_profile
  obtain ⟨Q,hQ,q⟩ := D.correction_bound
  refine ⟨D,_,e,hQ.add hP,?_⟩
  intro n
  rw [FiniteDecoder.correctedBits_eq,← FiniteDecoder.bitCode_eq]
  exact ⟨(g n).1,Nat.add_le_add (q n) (g n).2⟩

end GraphCounts.UnaryVerifier
