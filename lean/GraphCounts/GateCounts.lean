import GraphCounts.GeneratedProfile

/-! Exact gate counts for the register combinators and the final encoding. -/
namespace GraphCounts.Register.Code
open Arithmetic Finset
variable {ι κ σ : Type}

theorem rewire_gates (p : Code ι κ) (w : ι → Src σ) :
    (p.rewire w).gates = p.gates := by
  induction p generalizing σ with
  | ret => rfl
  | gate op a b t ih => simp only [rewire,gates,ih]

theorem seq_gates (p : Code ι κ) (q : Code κ σ) :
    (p.seq q).gates = p.gates + q.gates := by
  induction p with
  | ret => simp only [seq,rewire_gates,gates,zero_add]
  | gate op a b t ih => simp only [seq,gates,ih]; omega

theorem post_gates (p : Code ι κ) (w : σ → Src κ) : (p.post w).gates = p.gates := by
  simp only [post,seq_gates,gates,add_zero]

theorem keep_gates (p : Code ι κ) : p.keep.gates = p.gates := by
  induction p with
  | ret => rfl
  | gate op a b t ih => simp only [keep,gates,post_gates,ih]

theorem pair_gates (p : Code ι κ) (q : Code ι σ) :
    (p.pair q).gates = p.gates + q.gates := by
  simp only [pair,seq_gates,keep_gates,post_gates,rewire_gates]

theorem binary_gates (op : Op) (p q : Code ι Unit) :
    (binary op p q).gates = p.gates+q.gates+1 := by
  simp only [binary,seq_gates,pair_gates,gates,one]

theorem tab_gates (k : ℕ) (f : Fin k → Code ι Unit) :
    (tab k f).gates = ∑ i, (f i).gates := by
  induction k with
  | zero => simp [tab,gates]
  | succ k ih => rw [tab,post_gates,pair_gates,ih,Fin.sum_univ_succ]

theorem lower_size (p : Code ι κ) (idx : ι → ℕ) (o : κ) :
    p.gates + 1 ≤ (Stack.lower idx o p).space := by
  induction p with
  | ret => simp [gates,Stack.lower,Stack.Program.space]; omega
  | gate op a b t ih =>
    have h := ih (Stack.next idx) o
    simp only [gates,Stack.lower,Stack.Program.space]
    omega

end GraphCounts.Register.Code
