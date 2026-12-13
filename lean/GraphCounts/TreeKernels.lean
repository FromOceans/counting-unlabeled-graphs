import GraphCounts.TreeNewton

/-! Size of the weight and marked kernels. The degree-zero sample
is a single wire and requires its own constant term. -/
namespace GraphCounts.Register.Tree

def samples (d : ℕ) :=
  rows (2*d+1) fun i => expr (Formula.sample (query d i) d i)

theorem samples_size (d : ℕ) :
    (samples d).nodes ≤ 6*(samples d).code.gates+5 := by
  by_cases h : d = 0
  · subst d
    have e : (samples 0).nodes = 5 := rfl
    omega
  · apply le_trans _ (Nat.add_le_add_left (show 1 ≤ 5 by decide) _)
    apply expr_rows
    intro i
    rw [Formula.sample_code,Code.sampleCode,if_neg h,Code.binary_gates]
    omega

def weight (n d : ℕ) :=
  let a := (samples d).seq (newton (start d) (2*d))
  let b := expr (Formula.linear n id (id : Fin (2*d+1) → _) (2*d+1))
  (a.seq b).seq (expr (Formula.scale n d))

theorem weight_code (n d : ℕ) : (weight n d).code = Code.weightCode n d := by
  simp only [weight,samples,code,rows_code,expr_code,Formula.sample_code,newton_code,
    Formula.linear_code,Formula.scale_code,Code.weightCode,Code.sampleRow]

theorem weight_size (n d : ℕ) : (weight n d).nodes+4 ≤ 26*(weight n d).code.gates := by
  have a := samples_size d
  have b := newton_size (start d) (2*d)
  have h : 1 ≤ (expr (Formula.scale n d)).code.gates := by
    rw [expr_code,Formula.scale_code,Code.scaleCode,Code.binary_gates]
    omega
  simp only [weight,nodes,code,Code.seq_gates,expr_size]
  omega

def blocks (p : Mark.Plan) (h : ℕ) :=
  rows (p.B+1) fun i => expr (Formula.block p h i)

def refineStep (p : Mark.Plan) (b h : ℕ) :=
  ((blocks p h).seq (newton p.x p.B)).seq (expr (Formula.restore p b h))

theorem refine_code (p : Mark.Plan) (b h : ℕ) :
    (refineStep p b h).code = Code.refineCode p b h := by
  simp only [refineStep,blocks,code,rows_code,expr_code,Formula.block_code,newton_code,
    Formula.restore_code,Code.refineCode,Code.blockRow]

theorem refine_size (p : Mark.Plan) (b h : ℕ) :
    (refineStep p b h).nodes+5 ≤ 26*(refineStep p b h).code.gates := by
  have a : (blocks p h).nodes ≤ 6*(blocks p h).code.gates+1 := by
    apply expr_rows
    intro i
    rw [Formula.block_code,Code.blockCode,Code.binary_gates]
    omega
  have t := newton_size p.x p.B
  have w : 1 ≤ (expr (Formula.restore p b h)).code.gates := by
    rw [expr_code,Formula.restore_code,Code.restoreCode,Code.binary_gates]
    omega
  simp only [refineStep,nodes,code,Code.seq_gates,expr_size]
  omega

end GraphCounts.Register.Tree
