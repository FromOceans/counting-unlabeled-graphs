import GraphCounts.RestoreCost

/-! Compose digit extraction, cached interpolation and restoration at an internal node. -/
namespace GraphCounts.Arithmetic
open Mark.Joint Finset

def blocks (p : Mark.Plan) (v : Fin (p.B+1) → ℕ) (h : ℕ) :=
  vector fun j : Fin (p.B+1) =>
    let z := blockAt p h j (v j)
    (z.val,cost z.log)

def digits (p : Mark.Plan) (w : Fin (p.B+1) → ℕ × ℕ) (j : ℕ) :=
  if hj : j < p.B+1 then (w ⟨j,hj⟩).1 else 0

theorem digits_eq (p : Mark.Plan) (v : Fin (p.B+1) → ℕ) (h : ℕ) :
    digits p (blocks p v h) = p.sample v h := by
  funext j
  simp only [digits,blocks,vector_eq,blockAt,block_out,Mark.Plan.sample]

def refineRun (p : Mark.Plan) (v : Fin (p.B+1) → ℕ) (b h : ℕ) : ℕ × ℕ :=
  let w := blocks p v h
  let t := reconstruct p.x p.B (digits p w)
  let z := restoreRun p b h (t.1 b)
  (z.val,(∑ i, (w i).2) + cost t.2 + cost z.log)

theorem refine_out (p : Mark.Plan) (v : Fin (p.B+1) → ℕ) (b h : ℕ) :
    (refineRun p v b h).1 = Mark.refineStep p v b h := by
  simp only [refineRun,digits_eq,reconstruct_eq,restore_out]

theorem refine_budget :
    ∃ P, NatPolynomial P ∧ ∀ {p : Mark.Plan} {r b h : ℕ} (v : Fin (p.B+1) → ℕ),
      Mark.Fits p r → b ≤ p.B → h ≤ r → (∀ i, v i ≤ 2^(2*(r*r))) →
      (refineRun p v b h).2 ≤ P r := by
  obtain ⟨A,hA,a⟩ := block_budget
  obtain ⟨B,hB,z⟩ := restore_budget
  have g := (NatPolynomial.var.add (.const 1)).mul hA
  refine ⟨_,(g.add newton_poly).add hB,?_⟩
  intro p r b h v f hb hh hv
  simp only [refineRun,digits_eq,reconstruct_eq]
  refine Nat.add_le_add (Nat.add_le_add ?_ (newton_cost (f.samples v h) f.x f.B le_rfl))
    (z v f hb hh)
  have each (i : Fin (p.B+1)) (_ : i ∈ univ) : (blocks p v h i).2 ≤ A r := by
    simp only [blocks,vector_eq]
    exact a f hh (Nat.le_of_lt_succ i.isLt) (hv i)
  apply (sum_le_sum each).trans
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_right f.B 1)

end GraphCounts.Arithmetic
