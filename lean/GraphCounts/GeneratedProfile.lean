import GraphCounts.LengthTrace

/-! An instrumented generator including arithmetic for length expressions,
joint preparation, correction and numerical literals. -/
namespace GraphCounts.FiniteDecoder
open Register Decode.Row Arithmetic Mark.Joint

def generate (D : FiniteDecoder) (n : ℕ) :=
  let m := D.steps.traced n
  let l := D.length.traced n
  let w := D.width.traced n
  let r := Scalar.bin .add m (Scalar.lit 1)
  let p := Filter.compile D.plan
  let check := fun s u => (p.run (Filter.environment 6 n l.val m.val s u).fast).ok
  let f := correctionRun D.plan.T r.val
  let q := Formula.targets check (Tables.groupBudget r.val 6) f.data.val
  let z := Formula.divide r.val
  let code := Code.prefixCode w.val (q.1.seq z.emit)
  let e := (cost r.log + cost l.log) + cost w.log
  ((Stack.lower Fin.val () code).pack,((e + q.2) + z.fee) + (cost f.data.log + f.extra))

private theorem pack_width {k l : ℕ} (p : Code ℕ Unit) (h : k = l) :
    (Stack.lower Fin.val () (Code.prefixCode k p)).pack =
    (Stack.lower Fin.val () (Code.prefixCode l p)).pack := by subst l; rfl

theorem generate_eq (D : FiniteDecoder) (n : ℕ) :
    (D.generate n).1 = D.emit n := by
  rw [← correctedBits_eq]
  simp only [generate,Formula.targets_eq,Formula.divide_code,correctedBits,corrected,
    Scalar.bin,Scalar.lit,Event.out,Op.eval,LengthExpr.traced_val]
  exact pack_width _ (D.width.traced_val n)

theorem generate_bound (D : FiniteDecoder) : FeeBound id (fun n => (D.generate n).2) := by
  obtain ⟨A,hA,a⟩ := (D.steps.traced_control.add (fixedTiny 1)).ctrl
  obtain ⟨B,hB,b⟩ := D.length.traced_fee
  obtain ⟨C,hC,c⟩ := D.width.traced_fee
  obtain ⟨P,hP,g⟩ := Formula.targets_bound (D.c+(6+6))
  obtain ⟨Q,hQ,q⟩ := Formula.divide_bound
  obtain ⟨T,hT,t⟩ := D.correction_bound
  have x := D.steps.poly.add (.const 1)
  have e := (hA.add hB).add hC
  have y := hP.comp ((Tables.budget_poly 6).comp x)
  refine ⟨_,((e.add y).add (hQ.comp x)).add hT,?_⟩
  intro n
  have z : (Scalar.bin .add (D.steps.traced n) (Scalar.lit 1)).val = D.steps.eval n+1 := by
    simp [Scalar.bin,Scalar.lit,Event.out,Op.eval,LengthExpr.traced_val]
  simp only [generate,z]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (a n).2 (b n)) (c n)) (g _ _ _)) (q _)) (t n)

end GraphCounts.FiniteDecoder

namespace GraphCounts.UnaryVerifier
open Mark.Joint
variable {A Q : Type} [Fintype A] [Fintype Q] (V : UnaryVerifier A Q)

theorem generated_profile :
    ∃ (D : FiniteDecoder) (P : ℕ → ℕ), D.width.eval = V.queries ∧ NatPolynomial P ∧
      ∀ n, Stack.execute (D.generate n).1 (D.feed a n) = (V.witnesses n).bits ∧
        (D.generate n).2 + (V.screening n + (V.setupCharge n + (D.generate n).1.length +
          (D.program n).work (D.feed a n))) ≤ P n := by
  obtain ⟨D,P,e,hP,g⟩ := V.screening_profile
  obtain ⟨Q,hQ,q⟩ := D.generate_bound
  refine ⟨D,_,e,hQ.add hP,?_⟩
  intro n
  rw [FiniteDecoder.generate_eq,← FiniteDecoder.bitCode_eq]
  exact ⟨(g n).1,Nat.add_le_add (q n) (g n).2⟩

end GraphCounts.UnaryVerifier
