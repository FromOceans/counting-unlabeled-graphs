import GraphCounts.EventProfile

/-! Typed straight-line programs. Each gate extends the register context
by one slot. A source can only name an input, an earlier result or a literal.
The program is fixed before any of the input words are supplied. -/
namespace GraphCounts.Register
open Arithmetic

inductive Src (ι : Type)
  | lit (n : ℕ)
  | slot (i : ι)

inductive Code : Type → Type → Type 1
  | ret {ι κ} (outputs : κ → Src ι) : Code ι κ
  | gate {ι κ} (op : Op) (x y : Src ι) (rest : Code (Option ι) κ) : Code ι κ

variable {ι κ σ τ : Type}

def Src.read (v : ι → ℕ) : Src ι → ℕ
  | .lit n => n
  | .slot i => v i

def Src.subst (f : ι → Src σ) : Src ι → Src σ
  | .lit n => .lit n
  | .slot i => f i

theorem Src.subst_read (f : ι → Src σ) (v : σ → ℕ) (x : Src ι) :
    (x.subst f).read v = x.read (fun i => (f i).read v) := by cases x <;> rfl

def extend {α : Type} (v : ι → α) (x : α) : Option ι → α
  | none => x
  | some i => v i

def lift (f : ι → Src σ) : Option ι → Src (Option σ) :=
  extend (fun i => (f i).subst (fun j => .slot (some j))) (.slot none)

theorem lift_read (f : ι → Src σ) (v : σ → ℕ) (x : ℕ) :
    (fun i => (lift f i).read (extend v x)) = extend (fun i => (f i).read v) x := by
  funext i
  cases i with
  | none => rfl
  | some j => simp only [lift,extend]; cases f j <;> rfl

namespace Code

def run {ι κ : Type} : Code ι κ → (ι → ℕ) → (κ → ℕ) × List Event
  | .ret w,v => (fun i => (w i).read v,[])
  | .gate op x y rest,v =>
    let e : Event := ⟨op,x.read v,y.read v⟩
    let t := rest.run (extend v e.out)
    (t.1,e::t.2)

def gates {ι κ : Type} : Code ι κ → ℕ
  | .ret _ => 0
  | .gate _ _ _ rest => rest.gates+1

theorem run_length (p : Code ι κ) (v : ι → ℕ) : (p.run v).2.length = p.gates := by
  induction p with
  | ret => rfl
  | gate op x y rest ih => simp only [run,List.length_cons,gates,ih]

def rewire {ι κ σ : Type} (f : ι → Src σ) : Code ι κ → Code σ κ
  | .ret w => .ret (fun j => (w j).subst f)
  | .gate op x y rest => .gate op (x.subst f) (y.subst f) (rest.rewire (lift f))

theorem rewire_run (p : Code ι κ) (f : ι → Src σ) (v : σ → ℕ) :
    (p.rewire f).run v = p.run (fun i => (f i).read v) := by
  induction p generalizing σ with
  | ret => simp only [rewire,run,Src.subst_read]
  | gate op x y rest ih => simp only [rewire,run,ih,Src.subst_read,lift_read]

def seq {ι κ σ : Type} : Code ι κ → Code κ σ → Code ι σ
  | .ret w,q => q.rewire w
  | .gate op x y rest,q => .gate op x y (rest.seq q)

theorem seq_run (p : Code ι κ) (q : Code κ σ) (v : ι → ℕ) :
    (p.seq q).run v =
      ((q.run (p.run v).1).1,(p.run v).2 ++ (q.run (p.run v).1).2) := by
  induction p with
  | ret w => simp only [seq,rewire_run,run,List.nil_append]
  | gate op x y rest ih => simp only [seq,run,ih,List.cons_append]

def post (p : Code ι κ) (f : σ → Src κ) : Code ι σ := p.seq (.ret f)

theorem post_run (p : Code ι κ) (f : σ → Src κ) (v : ι → ℕ) :
    (p.post f).run v = (fun i => (f i).read (p.run v).1,(p.run v).2) := by
  simp only [post,seq_run,run,List.append_nil]

end Code
end GraphCounts.Register
