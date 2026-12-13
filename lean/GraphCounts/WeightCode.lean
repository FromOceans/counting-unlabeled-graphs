import GraphCounts.SampleCode

/-! A data-independent arithmetic program for a weight. The same program
works on arbitrary sample arrays. The polynomial charge uses correct answers. -/
namespace GraphCounts.Register.Code
open Arithmetic Mark.Joint
variable {ι κ : Type}

structure Computes (p : Code ι Unit) (v : ι → ℕ) (z : ℕ × ℕ) : Prop where
  val : p.out v = z.1
  work : p.costAt v ≤ z.2

theorem seq_out (p : Code ι κ) (q : Code κ Unit) (v : ι → ℕ) :
    (p.seq q).out v = q.out (p.run v).1 := by rw [out,seq_run]; rfl

def weightCode (n d : ℕ) : Code (Fin (2*d+1)) Unit :=
  let p := (sampleRow d).seq (newton (start d) (2*d))
  (p.seq (linear n id id (2*d+1))).seq (scaleCode n d)

theorem weight_spec (n d : ℕ) (v : Fin (2*d+1) → ℕ) :
    (weightCode n d).Computes v (weightRun n d v) := by
  let a := sampleRow d
  let b := newton (start d) (2*d)
  let p := a.seq b
  let q := linear n id (id : Fin (2*d+1) → _) (2*d+1)
  let f := Arithmetic.normalized d v
  let t := reconstruct (start d) (2*d) f
  have h := newton_spec (start d) (2*d) f (a.run v).1 (sample_row_val d v)
  have e (i : Fin (2*d+1)) : (p.run v).1 i = t.1 i.val := by
    rw [show p = a.seq b by rfl,seq_run]
    exact congrFun h.1 i
  have g := linear_model n id id (p.run v).1 t.1 e (2*d+1) le_rfl
  have y : ((p.seq q).run v).1 () = (dot n id t.1 (2*d+1)).1 := by
    rw [seq_run]
    exact g.val
  have s := scale_model n d ((p.seq q).run v).1
  rw [y] at s
  change ((p.seq q).seq (scaleCode n d)).Computes v _
  constructor
  · rw [seq_out]
    exact s.val
  · rw [seq_cost,seq_cost]
    apply Nat.add_le_add _ s.work
    apply Nat.add_le_add _ g.work
    rw [show p = a.seq b by rfl,seq_cost]
    exact Nat.add_le_add (sample_row_cost d v) h.2

theorem weight_correct (n c : ℕ) (hc : c ≤ n)
    (v : Fin (2*(n-c)+1) → ℕ) (hv : ∀ i, v i = a (query (n-c) i)) :
    (weightCode n (n-c)).out v = A n c ∧
    (weightCode n (n-c)).costAt v ≤ leafBudget n := by
  have h := weight_spec n (n-c) v
  refine ⟨h.val.trans ((weight_out _ _ _).trans (recoverA_correct n c hc v hv)),?_⟩
  exact h.work.trans (weight_cost (Call.radius 0 n) (query_bound n c (Fin.last _)) hv)

end GraphCounts.Register.Code
