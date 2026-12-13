import GraphCounts.TreeRows

/-! Linear construction-tree size for the entire Newton recursion. -/
namespace GraphCounts.Register.Tree

def diff (k : ℕ) (i : Fin k) : Formula (Fin (k+1)) :=
  .op .sub (.input i.succ) (.input i.castSucc)

def forward (k : ℕ) := rows k fun i => expr (diff k i)

theorem forward_code (k : ℕ) : (forward k).code = Code.forward k := by
  rw [forward,rows_code]
  rfl

theorem forward_size (k : ℕ) : (forward k).nodes ≤ 6*(forward k).code.gates+1 := by
  apply expr_rows
  intro i
  rw [diff,Formula.emit,Code.binary_gates]
  omega

def back (x k : ℕ) : Tree (Fin (k+1) ⊕ Fin k) (Fin (k+1)) :=
  (expr (Formula.headRow x k)).keep.post
    (Fin.cases (.slot (.inr ())) (fun i => .slot (.inl (.inr i))))

theorem back_code (x k : ℕ) : (back x k).code = Code.back x k := by
  simp only [back,post,code,expr_code,Formula.headRow,Formula.emit,
    Formula.linear_code,Code.back,Code.post,Code.headCode]

theorem back_size (x k : ℕ) :
    (back x k).nodes = 2*(back x k).code.gates+4 ∧ 1 ≤ (back x k).code.gates := by
  simp only [back,post,nodes,code,Code.seq_gates,Code.keep_gates,Code.gates,expr_size]
  rw [expr_code,Formula.headRow,Formula.emit,Code.binary_gates]
  omega

def newton (x : ℕ) : (d : ℕ) → Tree (Fin (d+1)) (Fin (d+1))
  | 0 => .ret Src.slot
  | d+1 => ((forward (d+1)).seq (newton x d)).keep.seq (back x (d+1))

theorem newton_code (x d : ℕ) : (newton x d).code = Code.newton x d := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [newton,code,forward_code,back_code,ih,Code.newton]

theorem newton_size (x d : ℕ) : (newton x d).nodes ≤ 10*(newton x d).code.gates+1 := by
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    have a := forward_size (d+1)
    obtain ⟨b,c⟩ := back_size x (d+1)
    simp only [newton,nodes,code,Code.seq_gates,Code.keep_gates]
    omega

end GraphCounts.Register.Tree
