import GraphCounts.NewtonFormula

/-! Compile complete numerical kernels. The fee projection is independent
of the input vector and bounded by the trace for any legal vector. -/
namespace GraphCounts.Register.Formula
open Arithmetic Mark.Joint Finset

def weight (n d : ℕ) :=
  let s := Code.material fun i : Fin (2*d+1) => sample (query d i) d i
  let a := Code.tab (2*d+1) fun i => (s i).emit
  let b := newton (start d) (2*d)
  let c := linear n id (id : Fin (2*d+1) → _) (2*d+1)
  let z := scale n d
  (((a.seq b.1).seq c.emit).seq z.emit,(∑ i, (s i).fee) + b.2 + c.fee + z.fee)

theorem weight_code (n d : ℕ) : (weight n d).1 = Code.weightCode n d := by
  simp only [weight,Code.material_eq,sample_code,newton_code,linear_code,scale_code,
    Code.weightCode,Code.sampleRow]

theorem weight_fee (n d : ℕ) (v : Fin (2*d+1) → ℕ) :
    (weight n d).2 ≤ (weightRun n d v).2 := by
  simp only [weight,Code.material_eq,weightRun]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (sum_le_sum fun i _ => sample_fee _ _ _ _) (newton_fee _ _ _))
    (linear_fee _ _ _ _ _)) (scale_fee _ _ _)

def refineStep (p : Mark.Plan) (b h : ℕ) :=
  let s := Code.material (block p h)
  let a := Code.tab (p.B+1) fun i => (s i).emit
  let t := newton p.x p.B
  let z := restore p b h
  ((a.seq t.1).seq z.emit,(∑ i, (s i).fee) + t.2 + z.fee)

theorem refine_code (p : Mark.Plan) (b h : ℕ) :
    (refineStep p b h).1 = Code.refineCode p b h := by
  simp only [refineStep,Code.material_eq,block_code,newton_code,restore_code,
    Code.refineCode,Code.blockRow]

theorem refine_fee (p : Mark.Plan) (v : Fin (p.B+1) → ℕ) (b h : ℕ) (hb : b ≤ p.B) :
    (refineStep p b h).2 ≤ (refineRun p v b h).2 := by
  let w := blocks p v h
  let t := reconstruct p.x p.B (digits p w)
  have z := fee_le (fun i => t.1 i.val) (restore p b h)
  rw [restore_eval _ _ _ hb] at z
  simp only [refineStep,Code.material_eq,refineRun]
  apply Nat.add_le_add _ z
  apply Nat.add_le_add _ (newton_fee _ _ _)
  apply sum_le_sum
  intro i _
  simp only [blocks,vector_eq]
  exact fee_le v (block p h i)

end GraphCounts.Register.Formula
