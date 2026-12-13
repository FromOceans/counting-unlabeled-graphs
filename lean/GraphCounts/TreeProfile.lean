import GraphCounts.TreeSum

/-! A uniform bound on visits to register and tree constructors in terms
of the bit length of the emitted program. -/
namespace GraphCounts.FiniteDecoder
open Register Arithmetic Decode.Row Mark.Joint

def tree (D : FiniteDecoder) (n : ℕ) : Tree (Fin (D.width.eval n)) Unit :=
  let m := D.steps.eval n
  let p := Filter.compile D.plan
  let check := fun s u => (p.run (Filter.environment 6 n (D.length.eval n) m s u).fast).ok
  let f := correctionRun D.plan.T (m+1)
  let a := Tree.targets check (Tables.groupBudget (m+1) 6) f.data.val
  let b := a.seq (Tree.expr (Formula.divide (m+1)))
  b.rename fun j => if h : j < D.width.eval n then .slot ⟨j,h⟩ else .lit 0

theorem tree_code (D : FiniteDecoder) (n : ℕ) : (D.tree n).code = D.compile n := by
  rw [← screened_eq,← corrected_eq]
  simp only [tree,Tree.code,Tree.targets_code,Tree.expr_code,Formula.divide_code,
    corrected,Code.prefixCode]

theorem tree_size (D : FiniteDecoder) (n : ℕ) :
    (D.tree n).nodes ≤ 26*(D.tree n).code.gates+2 := by
  have h {ι κ : Type} (p : Tree ι Unit) (w : ι → Src κ) (hp : p.Compact) :
      (p.rename w).nodes ≤ 26*(p.rename w).code.gates+2 := by
    rw [Tree.nodes,Tree.code,Code.rewire_gates]
    exact Nat.add_le_add_right hp 1
  apply h
  apply Tree.Compact.after (Tree.targets_size _ _ _)
  rw [Formula.divide_code,Code.finishCode,Code.binary_gates]
  omega

def wire (D : FiniteDecoder) (n : ℕ) :=
  let q := (D.tree n).run
  ((Stack.lower Fin.val () q.1).pack,q.2)

theorem wire_eq (D : FiniteDecoder) (n : ℕ) : (D.wire n).1 = D.emit n := by
  simp only [wire,Tree.run_code,tree_code,emit,program]

def visitLimit (g : ℕ) := (26*g+2)*(5*g+11)

theorem visitLimit_poly : NatPolynomial visitLimit :=
  (((NatPolynomial.const 26).mul .var).add (.const 2)).mul
    (((NatPolynomial.const 5).mul .var).add (.const 11))

theorem wire_bound (D : FiniteDecoder) (n : ℕ) :
    (D.wire n).2 ≤ visitLimit (D.emit n).length := by
  have g := Code.lower_size (D.tree n).code Fin.val ()
  have e : (D.tree n).code.gates ≤ (D.emit n).length := by
    rw [emit,program,Stack.program_length,← tree_code]
    exact (Nat.le_succ _).trans g
  exact (D.tree n).visits.trans ((Nat.mul_le_mul_right _ (D.tree_size n)).trans
    (poly_mono visitLimit_poly e))

end GraphCounts.FiniteDecoder

namespace GraphCounts.UnaryVerifier
open Mark.Joint FiniteDecoder Decode.Row
variable {A Q : Type} [Fintype A] [Fintype Q] (V : UnaryVerifier A Q)

theorem wiring_profile :
    ∃ (D : FiniteDecoder) (P : ℕ → ℕ), D.width.eval = V.queries ∧ NatPolynomial P ∧
      ∀ n, Stack.execute (D.wire n).1 (D.feed a n) = (V.witnesses n).bits ∧
        (D.wire n).2 + ((D.generate n).2 + (V.screening n + (V.setupCharge n +
          (D.wire n).1.length + (D.program n).work (D.feed a n)))) ≤ P n := by
  obtain ⟨D,P,e,hP,g⟩ := V.generated_profile
  refine ⟨D,_,e,(visitLimit_poly.comp hP).add hP,?_⟩
  intro n
  have t := g n
  rw [generate_eq] at t
  rw [wire_eq]
  have l : (D.emit n).length ≤ P n := by omega
  exact ⟨t.1,Nat.add_le_add ((D.wire_bound n).trans (poly_mono visitLimit_poly l)) t.2⟩

end GraphCounts.UnaryVerifier
