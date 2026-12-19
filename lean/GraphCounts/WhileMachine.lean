import GraphCounts.FinitePC

/-! Compile structured control into an ordinary finite state machine.
A final idle transition records a Boolean function of the output tops. -/
namespace GraphCounts.While
open Multi
variable {I A : Type}

def last : Code I A := .act (fun _ => idle)

abbrev Control (p : Code I A) := Label (p.seq last) × Bool

def boot (p : Code I A) : Control p :=
  (⟨[p,last],by
    apply List.mem_cons_of_mem
    rw [positions]
    exact List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inl (entry _ _)))⟩,false)

def machine (p : Code I A) (answer : Test I A) : Machine I A (Control p) where
  next q v := (jump q.1 v,answer v)
  cmd q v := (dispatch q.1.val v).2
  done q := q.1.val.isEmpty
  accept q := q.2

def forget {p : Code I A} (x : State I A (Control p)) := (x.control.1.val,x.data)

variable (p : Code I A) (answer : Test I A)

theorem forget_step (x : State I A (Control p)) :
    forget (advance (machine p answer) x) = step (forget x) := by
  by_cases e : x.control.1.val = []
  · simp [forget,advance,machine,e,step,dispatch,update_idle]
  · have f : x.control.1.val.isEmpty = false := by simp [e]
    simp only [forget,advance,machine,f,Bool.false_eq_true,if_false,jump,step]

theorem forget_run (s : Stacks I A) (n : ℕ) :
    forget ((advance (machine p answer))^[n] ⟨boot p,s⟩) = step^[n] ([p,last],s) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',forget_step,ih,Function.iterate_succ_apply']

def exit (p : Code I A) (a : Bool) : Control p :=
  (⟨[],List.mem_cons_self⟩,a)

theorem record (x : State I A (Control p)) (t : Stacks I A) (e : forget x = ([last],t)) :
    advance (machine p answer) x = ⟨exit p (answer (column t 0)),t⟩ := by
  rcases x with ⟨⟨⟨pc,h⟩,z⟩,s⟩
  simp only [forget,Prod.mk.injEq] at e
  obtain ⟨rfl,rfl⟩ := e
  rfl

theorem compile {s t : Stacks I A} {n : ℕ} (h : Exec p s t n) :
    (advance (machine p answer))^[n+1] ⟨boot p,s⟩ = ⟨exit p (answer (column t 0)),t⟩ := by
  rw [Function.iterate_succ_apply']
  exact record _ _ _ _ ((forget_run p answer s n).trans (h.steps [last]))

theorem compile_le {s t : Stacks I A} {n k : ℕ} (h : Exec p s t n) (hk : n ≤ k) :
    (advance (machine p answer))^[k+1] ⟨boot p,s⟩ = ⟨exit p (answer (column t 0)),t⟩ := by
  induction k,hk using Nat.le_induction with
  | base => exact compile _ _ h
  | succ k _ ih =>
    rw [Function.iterate_succ_apply',ih]
    rfl

end GraphCounts.While
