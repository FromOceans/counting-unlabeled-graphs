import GraphCounts.SymmetryFee

/-! Replace the old acceptance test inside the actual compiler and account
for the entire screening phase over the raw target rectangle. -/
namespace GraphCounts.FiniteDecoder
open Register Register.Code Decode.Row

def screened (D : FiniteDecoder) (n : ℕ) :=
  let m := D.steps.eval n
  let p := Filter.compile D.plan
  let check := fun s u => (p.run (Filter.environment 6 n (D.length.eval n) m s u).fast).ok
  let a := targetsCode check (Tables.groupBudget (m+1) 6) (D.plan.factor m)
  prefixCode (D.width.eval n) (a.seq (finishCode (m+1)))

theorem screened_eq (D : FiniteDecoder) (n : ℕ) : D.screened n = D.compile n := by
  unfold screened compile core
  rw [← Filter.test_eq]
  rfl

def bitCode (D : FiniteDecoder) (n : ℕ) := (Stack.lower Fin.val () (D.screened n)).pack

theorem bitCode_eq (D : FiniteDecoder) (n : ℕ) : D.bitCode n = D.emit n := by
  rw [bitCode,screened_eq]
  rfl

end GraphCounts.FiniteDecoder

namespace GraphCounts.UnaryVerifier
open Filter Arithmetic Decode Decode.Row Mark.Joint
variable {A Q : Type} [Fintype A] [Fintype Q] (V : UnaryVerifier A Q)

noncomputable def screening (n : ℕ) :=
  symFees V.groups (V.groupCap n) + allFees V.programData n (V.length n) (V.steps n)

theorem screening_bound : FeeBound id V.screening := by
  obtain ⟨P,hP,g⟩ := all_bound V.programData
  have x := ((NatPolynomial.var.add V.length_poly).add V.steps_poly).add (.const 1)
  have y := ((box_poly V.groups).mul (sym_poly V.groups)).comp V.groupCap_poly
  exact ⟨_,y.add (hP.comp x),fun n => Nat.add_le_add (sym_bound _ _) (g n _ _)⟩

theorem screening_profile :
    ∃ (D : FiniteDecoder) (P : ℕ → ℕ), D.width.eval = V.queries ∧ NatPolynomial P ∧
      ∀ n, Stack.execute (D.bitCode n) (D.feed a n) = (V.witnesses n).bits ∧
        V.screening n + (V.setupCharge n + (D.bitCode n).length +
          (D.program n).work (D.feed a n)) ≤ P n := by
  obtain ⟨D,P,e,hP,g⟩ := V.setup_profile
  obtain ⟨Q,hQ,q⟩ := V.screening_bound
  refine ⟨D,_,e,hQ.add hP,?_⟩
  intro n
  rw [FiniteDecoder.bitCode_eq]
  exact ⟨(g n).1,Nat.add_le_add (q n) (g n).2⟩

end GraphCounts.UnaryVerifier
