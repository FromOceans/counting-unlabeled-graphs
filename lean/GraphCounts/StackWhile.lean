import GraphCounts.ManyReduction

/-! Structured programs on a fixed family of stacks. Tests and commands
only inspect the top column. Each dispatch costs exactly one transition. -/
namespace GraphCounts.While
open Multi
variable {I A : Type}

abbrev Test (I A : Type) := Column I A → Bool
abbrev Act (I A : Type) := Column I A → Command I A

inductive Code (I A : Type) where
  | act (f : Act I A)
  | seq (p q : Code I A)
  | branch (b : Test I A) (p q : Code I A)
  | loop (b : Test I A) (p : Code I A)

abbrev PC (I A : Type) := List (Code I A)

def idle : Command I A := fun _ => .idle

def dispatch : PC I A → Column I A → PC I A × Command I A
  | [],_ => ([],idle)
  | .act f::k,v => (k,f v)
  | .seq p q::k,_ => (p::q::k,idle)
  | .branch b p q::k,v => ((if b v then p else q)::k,idle)
  | .loop b p::k,v => (if b v then p::.loop b p::k else k,idle)

def step (x : PC I A × Stacks I A) :=
  let z := dispatch x.1 (column x.2 0)
  (z.1,update z.2 x.2)

theorem update_idle (s : Stacks I A) : update idle s = s := rfl

inductive Exec : Code I A → Stacks I A → Stacks I A → ℕ → Prop
  | act (f : Act I A) (s : Stacks I A) : Exec (.act f) s (update (f (column s 0)) s) 1
  | seq {p q s t u x y} : Exec p s t x → Exec q t u y → Exec (.seq p q) s u (1+x+y)
  | yes {b : Test I A} {p q s t x} : b (column s 0) = true →
      Exec p s t x → Exec (.branch b p q) s t (1+x)
  | no {b : Test I A} {p q s t x} : b (column s 0) = false →
      Exec q s t x → Exec (.branch b p q) s t (1+x)
  | stop {b : Test I A} {p s} : b (column s 0) = false → Exec (.loop b p) s s 1
  | more {b : Test I A} {p s t u x y} : b (column s 0) = true →
      Exec p s t x → Exec (.loop b p) t u y → Exec (.loop b p) s u (1+x+y)

theorem Exec.steps {p : Code I A} {s t : Stacks I A} {n : ℕ} (h : Exec p s t n)
    (k : PC I A) : step^[n] (p::k,s) = (k,t) := by
  induction h generalizing k with
  | act => rfl
  | @seq p q s t u x y _ _ a b =>
    rw [show 1+x+y = y+(x+1) by omega,Function.iterate_add_apply,
      Function.iterate_succ_apply]
    change step^[y] (step^[x] (p::q::k,s)) = _
    rw [a,b]
  | @yes b p q s t x e _ a =>
    rw [add_comm,Function.iterate_succ_apply]
    simp only [step,dispatch,e,if_true,update_idle]
    exact a _
  | @no b p q s t x e _ a =>
    rw [add_comm,Function.iterate_succ_apply]
    simp only [step,dispatch,e,Bool.false_eq_true,if_false,update_idle]
    exact a _
  | stop e => simp [step,dispatch,e,update_idle]
  | @more b p s t u x y e _ _ a c =>
    rw [show 1+x+y = y+(x+1) by omega,Function.iterate_add_apply,
      Function.iterate_succ_apply]
    simp only [step,dispatch,e,if_true,update_idle]
    rw [a,c]

end GraphCounts.While
