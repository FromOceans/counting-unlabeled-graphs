import GraphCounts.StraightLine

/-! Lower typed sources to unary stack offsets or explicit bit literals.
The newest value is always at the head. No type-level indices or natural
number arithmetic are needed by the evaluator. -/
namespace GraphCounts.Stack
open Arithmetic Binary Register

abbrev Store := List Word

inductive Arg
  | imm (w : Word)
  | back (offset : List Unit)

def fetch : List Unit → Store → Word
  | [], x::_ => x
  | _::ds, _::xs => fetch ds xs
  | _, [] => []

def Arg.read (s : Store) : Arg → Word
  | .imm w => w
  | .back ds => fetch ds s

inductive Program
  | stop (a : Arg)
  | push (op : Op) (a b : Arg) (tail : Program)

def Program.eval : Program → Store → Word
  | .stop a,s => a.read s
  | .push op a b t,s => t.eval (Binary.run op (a.read s) (b.read s) :: s)

variable {ι : Type}

def address (idx : ι → ℕ) : Src ι → Arg
  | .lit n => .imm n.bits
  | .slot i => .back (List.replicate (idx i) ())

def next (idx : ι → ℕ) := extend (fun i => idx i + 1) 0

def lower {ι κ : Type} (idx : ι → ℕ) (o : κ) : Code ι κ → Program
  | .ret w => .stop (address idx (w o))
  | .gate op a b t => .push op (address idx a) (address idx b) (lower (next idx) o t)

structure Agrees (idx : ι → ℕ) (v : ι → ℕ) (s : Store) : Prop where
  bound : ∀ i, idx i < s.length
  read : ∀ i, fetch (List.replicate (idx i) ()) s = (v i).bits

variable {idx : ι → ℕ} {v : ι → ℕ} {s : Store}

theorem Agrees.arg (h : Agrees idx v s) (a : Src ι) :
    (address idx a).read s = (a.read v).bits := by
  cases a with
  | lit => rfl
  | slot i => exact h.read i

theorem Agrees.push (h : Agrees idx v s) (x : ℕ) :
    Agrees (next idx) (extend v x) (x.bits :: s) := by
  constructor
  · intro i
    cases i with
    | none => exact Nat.zero_lt_succ _
    | some i => exact Nat.succ_lt_succ (h.bound i)
  · intro i
    cases i with
    | none => rfl
    | some i => simp only [next,extend,List.replicate_succ,fetch,h.read]

theorem lower_eval {κ : Type} (o : κ) (p : Code ι κ) (h : Agrees idx v s) :
    (lower idx o p).eval s = ((p.run v).1 o).bits := by
  induction p generalizing s with
  | ret w => exact h.arg (w o)
  | gate op a b t ih =>
    let e : Event := ⟨op,a.read v,b.read v⟩
    rw [lower,Program.eval,h.arg,h.arg]
    rw [show Binary.run op (a.read v).bits (b.read v).bits = e.out.bits from event_out e]
    exact ih o (h.push e.out)

def inputs {k : ℕ} (v : Fin k → ℕ) : Store := List.ofFn fun i => (v i).bits

theorem fetch_eq (s : Store) (n : ℕ) : fetch (List.replicate n ()) s = s[n]?.getD [] := by
  induction n generalizing s with
  | zero => cases s <;> rfl
  | succ n ih =>
    cases s with
    | nil => simp [fetch]
    | cons x s => simp [List.replicate_succ,fetch,ih]

theorem initial {k : ℕ} (v : Fin k → ℕ) : Agrees Fin.val v (inputs v) := by
  constructor
  · intro i; simp [inputs]
  · intro i
    rw [fetch_eq]
    simp [inputs,i.isLt]

end GraphCounts.Stack
