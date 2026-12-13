import GraphCounts.Register

/-! Register sharing and parallel evaluation. Both branches may use the
original inputs. Each branch emits its instructions exactly once. -/
namespace GraphCounts.Register.Code
open Arithmetic
variable {ι κ σ τ : Type}

def keep {ι κ : Type} : Code ι κ → Code ι (ι ⊕ κ)
  | .ret w => .ret (Sum.elim Src.slot w)
  | .gate op x y rest =>
    .gate op x y (rest.keep.post
      (Sum.elim (fun i => .slot (.inl (some i))) (fun j => .slot (.inr j))))

theorem keep_run (p : Code ι κ) (v : ι → ℕ) :
    p.keep.run v = (Sum.elim v (p.run v).1,(p.run v).2) := by
  induction p with
  | ret w =>
    simp only [keep,run,Prod.mk.injEq,and_true]
    funext i
    cases i <;> rfl
  | gate op x y rest ih =>
    simp only [keep,run,post_run,ih,Prod.mk.injEq,and_true]
    funext i
    cases i <;> rfl

def pair (p : Code ι κ) (q : Code ι σ) : Code ι (κ ⊕ σ) :=
  let r : Code (ι ⊕ κ) σ := q.rewire (fun i => .slot (.inl i))
  p.keep.seq (r.keep.post
    (Sum.elim (fun i => .slot (.inl (.inr i))) (fun j => .slot (.inr j))))

theorem pair_run (p : Code ι κ) (q : Code ι σ) (v : ι → ℕ) :
    (p.pair q).run v =
      (Sum.elim (p.run v).1 (q.run v).1,(p.run v).2 ++ (q.run v).2) := by
  simp only [pair,seq_run,post_run,keep_run,rewire_run]
  apply Prod.ext
  · funext i
    cases i <;> rfl
  · rfl

def costAt (p : Code ι κ) (v : ι → ℕ) := cost (p.run v).2

theorem seq_cost (p : Code ι κ) (q : Code κ σ) (v : ι → ℕ) :
    (p.seq q).costAt v = p.costAt v + q.costAt (p.run v).1 := by
  simp only [costAt,seq_run,Scalar.cost_append]

theorem pair_cost (p : Code ι κ) (q : Code ι σ) (v : ι → ℕ) :
    (p.pair q).costAt v = p.costAt v + q.costAt v := by
  simp only [costAt,pair_run,Scalar.cost_append]

def one (x : Src ι) : Code ι Unit := .ret (fun _ => x)

def binary (op : Op) (p q : Code ι Unit) : Code ι Unit :=
  (p.pair q).seq (.gate op (.slot (.inl ())) (.slot (.inr ())) (one (.slot none)))

def out (p : Code ι Unit) (v : ι → ℕ) := (p.run v).1 ()

theorem one_out (x : Src ι) (v : ι → ℕ) : (one x).out v = x.read v := rfl

theorem binary_out (op : Op) (p q : Code ι Unit) (v : ι → ℕ) :
    (binary op p q).out v = op.eval (p.out v) (q.out v) := by
  simp only [out,binary,seq_run,pair_run]
  rfl

theorem binary_cost (op : Op) (p q : Code ι Unit) (v : ι → ℕ) :
    (binary op p q).costAt v =
      p.costAt v + q.costAt v + (Event.mk op (p.out v) (q.out v)).cost := by
  rw [binary,seq_cost,pair_cost,pair_run]
  simp [costAt,run,one,cost,out,Src.read]

theorem gates_le (p : Code ι κ) (v : ι → ℕ) : p.gates ≤ p.costAt v := by
  rw [← run_length p v]
  generalize h : (p.run v).2 = l
  unfold costAt
  rw [h]
  clear h
  induction l with
  | nil => exact Nat.zero_le _
  | cons e l ih =>
    simp only [cost,List.map_cons,List.sum_cons,List.length_cons]
    have a : 1 ≤ e.cost := by unfold Event.cost; exact Nat.one_le_pow _ _ (by omega)
    exact (Nat.add_comm _ _).le.trans (Nat.add_le_add a ih)

end GraphCounts.Register.Code
