import GraphCounts.TargetBuilder

/-! Generate the tree and its arithmetic fee together. Compile the resulting
tree directly and add its lookup, conversion and serialization charges. -/
namespace GraphCounts.FiniteDecoder
open Register Decode.Row Arithmetic Mark.Joint

def bindPrefix (k : ℕ) (t : Tree ℕ Unit) :=
  let q : Tree (Fin k) Unit :=
    t.rename fun j => if h : j < k then .slot ⟨j,h⟩ else .lit 0
  Flat.emit q Fin.val ()

def build (D : FiniteDecoder) (n : ℕ) :=
  let m := D.steps.traced n
  let l := D.length.traced n
  let w := D.width.traced n
  let r := Scalar.bin .add m (Scalar.lit 1)
  let p := Filter.compile D.plan
  let check := fun s u => (p.run (Filter.environment 6 n l.val m.val s u).fast).ok
  let f := correctionRun D.plan.T r.val
  let q := Builder.targets check (Tables.groupBudget r.val 6) f.data.val
  let z := Formula.divide r.val
  let b := bindPrefix w.val (q.1.seq (Tree.expr z))
  let e := (cost r.log + cost l.log) + cost w.log
  (b.1,b.2 + (((e + q.2) + z.fee) + (cost f.data.log + f.extra)))

theorem build_eq (D : FiniteDecoder) (n : ℕ) :
    D.build n = ((D.packed n).1,(D.packed n).2+(D.generate n).2) := by
  simp only [build,Builder.targets_eq,generate,Scalar.bin,Scalar.lit,Event.out,
    Op.eval,LengthExpr.traced_val]
  rfl

theorem build_bits (D : FiniteDecoder) (n : ℕ) : (D.build n).1 = D.emit n := by
  simp only [build_eq,packed_eq]

end GraphCounts.FiniteDecoder

namespace GraphCounts.UnaryVerifier
open Mark.Joint FiniteDecoder
variable {A Q : Type} [Fintype A] [Fintype Q] (V : UnaryVerifier A Q)

theorem builder_profile :
    ∃ (D : FiniteDecoder) (P : ℕ → ℕ), D.width.eval = V.queries ∧ NatPolynomial P ∧
      ∀ n, Stack.execute (D.build n).1 (D.feed a n) = (V.witnesses n).bits ∧
        (D.build n).2 + (V.screening n + (V.setupCharge n +
          (D.build n).1.length + (D.program n).work (D.feed a n))) ≤ P n := by
  obtain ⟨D,P,e,hP,g⟩ := V.packed_profile
  refine ⟨D,P,e,hP,?_⟩
  intro n
  rw [FiniteDecoder.build_eq]
  simp only [add_assoc] at g ⊢
  exact g n

end GraphCounts.UnaryVerifier
