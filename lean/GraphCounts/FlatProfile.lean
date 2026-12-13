import GraphCounts.PackInto

/-! The direct compiler with traced operand conversion and serialization. -/
namespace GraphCounts.Flat
open Arithmetic Register Stack
variable {ι κ : Type}

def emit (t : Tree ι κ) (idx : ι → ℕ) (o : κ) :=
  let u := direct t empty (initial idx)
  let x := u.env o
  let z := rebuildAll u.state x.ref
  let b := serialize z.1
  (b.1,(u.visits+x.depth)+z.2+b.2)

theorem emit_eq (t : Tree ι κ) (idx : ι → ℕ) (o : κ) :
    (emit t idx o).1 = (Stack.lower idx o t.code).pack := by
  simp only [emit,serialize_eq,rebuildAll_eq]
  exact congrArg Program.pack (compile_eq t idx o)

theorem emit_bound (t : Tree ι κ) (idx : ι → ℕ) (o : κ) :
    let l := (Stack.lower idx o t.code).space
    (emit t idx o).2 ≤ (compile t idx o).2 + l*charge (l+2) + l := by
  let l := (Stack.lower idx o t.code).space
  have h : Aligned empty.count (refs (initial idx)) idx := fun i => .original (idx i)
  have a := rebuild_bound (r := l) t.code empty h o (Nat.zero_add l).le
  rw [direct_eq] at a
  simp only [empty,lineFees,zero_add] at a
  have e := compile_eq t idx o
  simp only [compile] at e
  simp only [emit,serialize_eq,rebuildAll_eq,e,compile]
  exact Nat.add_le_add_right (Nat.add_le_add_left
    (by simpa only [rebuildAll_eq] using a) _) _

end GraphCounts.Flat

namespace GraphCounts.FiniteDecoder
open Mark.Joint Decode.Row

def packed (D : FiniteDecoder) (n : ℕ) := Flat.emit (D.tree n) Fin.val ()

theorem packed_eq (D : FiniteDecoder) (n : ℕ) : (D.packed n).1 = D.emit n := by
  simp only [packed,Flat.emit_eq,tree_code,emit,program]

def packedCap (l : ℕ) := pathCap l + l*Arithmetic.charge (l+2) + l

theorem packedCap_poly : NatPolynomial packedCap :=
  (pathCap_poly.add (NatPolynomial.var.mul
    (Arithmetic.charge_poly.comp (NatPolynomial.var.add (.const 2))))).add .var

theorem packed_bound (D : FiniteDecoder) (n : ℕ) :
    (D.packed n).2 ≤ packedCap (D.emit n).length := by
  have h := Flat.emit_bound (D.tree n) Fin.val ()
  rw [tree_code] at h
  have a := D.direct_bound n
  simp only [emit,program,Stack.program_length] at a ⊢
  exact h.trans (Nat.add_le_add (Nat.add_le_add a le_rfl) le_rfl)

end GraphCounts.FiniteDecoder

namespace GraphCounts.UnaryVerifier
open Mark.Joint FiniteDecoder Decode.Row
variable {A Q : Type} [Fintype A] [Fintype Q] (V : UnaryVerifier A Q)

theorem packed_profile :
    ∃ (D : FiniteDecoder) (P : ℕ → ℕ), D.width.eval = V.queries ∧ NatPolynomial P ∧
      ∀ n, Stack.execute (D.packed n).1 (D.feed a n) = (V.witnesses n).bits ∧
        (D.packed n).2 + ((D.generate n).2 + (V.screening n + (V.setupCharge n +
          (D.packed n).1.length + (D.program n).work (D.feed a n)))) ≤ P n := by
  obtain ⟨D,P,e,hP,g⟩ := V.generated_profile
  refine ⟨D,_,e,(packedCap_poly.comp hP).add hP,?_⟩
  intro n
  have t := g n
  rw [generate_eq] at t
  rw [packed_eq]
  have l : (D.emit n).length ≤ P n := by omega
  exact ⟨t.1,Nat.add_le_add ((D.packed_bound n).trans (poly_mono packedCap_poly l)) t.2⟩

end GraphCounts.UnaryVerifier
