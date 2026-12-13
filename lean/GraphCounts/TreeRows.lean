import GraphCounts.RegisterTree

/-! Formulas and tabulation as register construction trees. -/
namespace GraphCounts.Register.Tree
open Arithmetic Finset
variable {ι κ σ : Type}

def post (p : Tree ι κ) (w : σ → Src κ) := p.seq (.ret w)

def expr : Formula ι → Tree ι Unit
  | .input i => .ret fun _ => .slot i
  | .const s => .ret fun _ => .lit s.val
  | .op o x y => .bin o (expr x) (expr y)

theorem expr_code (e : Formula ι) : (expr e).code = e.emit := by
  induction e with
  | input | const => rfl
  | op o x y a b => simp only [expr,code,a,b,Formula.emit]

theorem expr_size (e : Formula ι) : (expr e).nodes = 2*(expr e).code.gates+1 := by
  induction e with
  | input | const => rfl
  | op o x y a b => simp only [expr,nodes,code,Code.binary_gates]; omega

def rows : (n : ℕ) → (Fin n → Tree ι Unit) → Tree ι (Fin n)
  | 0,_ => .ret Fin.elim0
  | n+1,f =>
    ((f 0).pair (rows n (fun i => f i.succ))).post
      (Fin.cases (.slot (.inl ())) (fun i => .slot (.inr i)))

theorem rows_code (k : ℕ) (f : Fin k → Tree ι Unit) :
    (rows k f).code = Code.tab k (fun i => (f i).code) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [rows,post,code,ih,Code.tab,Code.post]

theorem rows_size (k : ℕ) (f : Fin k → Tree ι Unit) :
    (rows k f).nodes = (∑ i, ((f i).nodes+3))+1 := by
  induction k with
  | zero => simp [rows,nodes]
  | succ k ih =>
    rw [Fin.sum_univ_succ]
    simp only [rows,post,nodes,ih]
    omega

theorem rows_le {k a : ℕ} {f : Fin k → Tree ι Unit}
    (h : ∀ i, (f i).nodes+3 ≤ a*(f i).code.gates) :
    (rows k f).nodes ≤ a*(rows k f).code.gates+1 := by
  rw [rows_size,rows_code,Code.tab_gates,Finset.mul_sum]
  exact Nat.add_le_add_right (sum_le_sum fun i _ => h i) _

theorem expr_rows {k : ℕ} (f : Fin k → Formula ι) (h : ∀ i, 1 ≤ (f i).emit.gates) :
    (rows k (fun i => expr (f i))).nodes ≤
      6*(rows k (fun i => expr (f i))).code.gates+1 := by
  apply rows_le
  intro i
  rw [expr_size,expr_code]
  have := h i
  omega

end GraphCounts.Register.Tree
