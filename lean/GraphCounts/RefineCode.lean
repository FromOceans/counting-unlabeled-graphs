import GraphCounts.MarkedCode

/-! One internal node of the compiled mark recursion. -/
namespace GraphCounts.Register.Code
open Arithmetic Mark.Joint

def refineCode (p : Mark.Plan) (b h : ℕ) : Code (Fin (p.B+1)) Unit :=
  ((blockRow p h).seq (newton p.x p.B)).seq (restoreCode p b h)

theorem refine_spec (p : Mark.Plan) (b h : ℕ) (hb : b ≤ p.B) (v : Fin (p.B+1) → ℕ) :
    (refineCode p b h).Computes v (refineRun p v b h) := by
  have g := newton_spec p.x p.B (digits p (blocks p v h)) ((blockRow p h).run v).1
    (block_row_val p h v)
  let q := (blockRow p h).seq (newton p.x p.B)
  have e (i : Fin (p.B+1)) :
      (q.run v).1 i = (reconstruct p.x p.B (digits p (blocks p v h))).1 i.val := by
    rw [show q = (blockRow p h).seq (newton p.x p.B) by rfl,seq_run]
    exact congrFun g.1 i
  have z := restore_model p b h hb (q.run v).1
  rw [e] at z
  change (q.seq (restoreCode p b h)).Computes v _
  constructor
  · rw [seq_out]
    exact z.val
  · rw [seq_cost]
    apply Nat.add_le_add _ z.work
    rw [show q = (blockRow p h).seq (newton p.x p.B) by rfl,seq_cost]
    exact Nat.add_le_add (block_row_cost p h v) g.2

variable {ι : Type}

theorem rows_spec {k : ℕ} (p : Fin k → Code ι Unit) (v : ι → ℕ)
    (z : Fin k → ℕ × ℕ) (h : ∀ i, (p i).Computes v (z i)) :
    ((tab k p).run v).1 = (fun i => (z i).1) ∧
      (tab k p).costAt v ≤ ∑ i, (z i).2 := by
  rw [tab_val,tab_cost]
  exact ⟨funext fun i => (h i).val,Finset.sum_le_sum fun i _ => (h i).work⟩

theorem refine_rows (p : Mark.Plan) (b h : ℕ) (hb : b ≤ p.B)
    (f : Fin (p.B+1) → Code ι Unit) (v : ι → ℕ)
    (z : Fin (p.B+1) → ℕ × ℕ) (hf : ∀ i, (f i).Computes v (z i)) :
    ((tab (p.B+1) f).seq (refineCode p b h)).Computes v
      (let t := refineRun p (fun i => (z i).1) b h
       (t.1,t.2 + ∑ i, (z i).2)) := by
  obtain ⟨a,d⟩ := rows_spec f v z hf
  have g := refine_spec p b h hb (fun i => (z i).1)
  constructor
  · rw [seq_out,a]
    exact g.val
  · rw [seq_cost,a,add_comm]
    exact Nat.add_le_add g.work d

end GraphCounts.Register.Code
