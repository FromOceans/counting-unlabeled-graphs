import GraphCounts.DirectDepth

/-! Translate permanent register numbers to stack offsets while popping
the reversed instruction list. No search for a producer is necessary. -/
namespace GraphCounts.Flat
open Register Stack
variable {ι κ : Type}

def arg (d : ℕ) : Ref → Arg
  | .imm n => .imm n.bits
  | .original i => .back (List.replicate (i+d) ())
  | .result i => .back (List.replicate (d-(i+1)) ())

def rewind : List Line → ℕ → Program → Program
  | [],_,p => p
  | a::l,d,p => rewind l (d-1) (.push a.op (arg (d-1) a.x) (arg (d-1) a.y) p)

def finish (s : State) (x : Ref) :=
  rewind s.lines s.count (.stop (arg s.count x))

inductive Position (d : ℕ) : Ref → ℕ → Prop
  | original (i : ℕ) : Position d (.original i) (i+d)
  | result (i : ℕ) (h : i < d) : Position d (.result i) (d-(i+1))

theorem Position.next {d j : ℕ} {x : Ref} (h : Position d x j) :
    Position (d+1) x (j+1) := by
  cases h with
  | original i => exact .original _
  | result i h =>
    rw [show d-(i+1)+1 = d+1-(i+1) by omega]
    exact .result _ (by omega)

def Aligned (d : ℕ) (v : ι → Ref) (idx : ι → ℕ) :=
  ∀ i, Position d (v i) (idx i)

variable {d : ℕ} {v : ι → Ref} {idx : ι → ℕ}

theorem Aligned.step (h : Aligned d v idx) :
    Aligned (d+1) (extend v (.result d)) (Stack.next idx) := by
  intro i
  cases i with
  | none =>
    change Position (d+1) (.result d) 0
    simpa using Position.result (d := d+1) d (Nat.lt_succ_self _)
  | some i => exact (h i).next

theorem Aligned.arg_eq (h : Aligned d v idx) (x : Src ι) :
    arg d (resolve v x) = Stack.address idx x := by
  cases x with
  | lit => rfl
  | slot i =>
    change arg d (v i) = .back (List.replicate (idx i) ())
    have e {x : Ref} {j : ℕ} (a : Position d x j) :
        arg d x = .back (List.replicate j ()) := by cases a <;> rfl
    exact e (h i)

theorem finish_eq (p : Code ι κ) (s : State) (h : Aligned s.count v idx) (o : κ) :
    finish (flatten p s v).1 ((flatten p s v).2 o) =
      rewind s.lines s.count (Stack.lower idx o p) := by
  induction p generalizing s with
  | ret w =>
    simp only [flatten,finish,mapSrc,h.arg_eq,Stack.lower]
  | gate op a b t ih =>
    rw [flatten,ih _ h.step]
    simp only [push,rewind,Nat.add_sub_cancel,h.arg_eq,Stack.lower]

def initial (idx : ι → ℕ) (i : ι) : Link := ⟨.original (idx i),1⟩

def compile (t : Tree ι κ) (idx : ι → ℕ) (o : κ) :=
  let y := direct t empty (initial idx)
  let z := y.env o
  (finish y.state z.ref,y.visits+z.depth)

theorem compile_eq (t : Tree ι κ) (idx : ι → ℕ) (o : κ) :
    (compile t idx o).1 = Stack.lower idx o t.code := by
  have h : Aligned empty.count (refs (initial idx)) idx := fun i => .original (idx i)
  have e := finish_eq t.code empty h o
  rw [direct_eq] at e
  exact e

end GraphCounts.Flat
