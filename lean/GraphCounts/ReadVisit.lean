import GraphCounts.WhileBound
import GraphCounts.RowRipple

/-! Scan one encoded store entry. A mirror stack records each consumed
bit. The load mode additionally collects the payload in reverse order. -/
namespace GraphCounts.While.Reader
open Multi Binary Stack

inductive Lane | pc | mem | buf | mirror | out
  deriving Fintype, DecidableEq

abbrev State := Stacks Lane Bool
abbrev Prog := Code Lane Bool

def env (p s b r o : Word) : State
  | .pc => p
  | .mem => s
  | .buf => b
  | .mirror => r
  | .out => o

def takeBit (keep : Bool) : Act Lane Bool := fun w i => match i with
  | .mem => .pop
  | .mirror => Row.save (w .mem)
  | .buf => if keep then Row.save (w .mem) else .idle
  | _ => .idle

def live : Test Lane Bool := fun w => (w .mem).getD false

def visit (k : Bool) : Prog :=
  .seq (.loop live (.seq (.act (takeBit false)) (.act (takeBit k)))) (.act (takeBit false))

def collect (k : Bool) (x b : Word) := if k then x.reverse ++ b else b

theorem take_exec (k a : Bool) (p s b r : Word) :
    Exec (.act (takeBit k)) (env p (a::s) b r [])
      (env p s (if k then a::b else b) (a::r) []) 1 := by
  convert Exec.act (takeBit k) (env p (a::s) b r []) using 1
  funext i; cases i <;> cases k <;> rfl

theorem scan_exec (k : Bool) (p x s b r : Word) :
    Exec (.loop live (.seq (.act (takeBit false)) (.act (takeBit k))))
      (env p (payload x ++ s) b r [])
      (env p (false::s) (collect k x b) ((payload x).reverse.tail ++ r) [])
      (4*x.length+1) := by
  induction x generalizing b r with
  | nil =>
    cases k <;> exact Exec.stop (by rfl)
  | cons a x ih =>
    have t := Exec.seq (take_exec false true p (a::(payload x ++ s)) b r)
      (take_exec k a p (payload x ++ s) b (true::r))
    have h := ih (if k then a::b else b) (a::true::r)
    have u : collect k (a::x) b = collect k x (if k then a::b else b) := by
      cases k <;> simp [collect]
    have v : (payload (a::x)).reverse.tail ++ r =
        (payload x).reverse.tail ++ (a::true::r) := by
      have m : (payload x).reverse ≠ [] := by
        intro e
        have l := congrArg List.length e
        simp [payload_length] at l
      rw [payload,List.reverse_cons,List.reverse_cons]
      cases e : (payload x).reverse with
      | nil => exact False.elim (m e)
      | cons => simp
    rw [u,v,List.length_cons,show 4*(x.length+1)+1 = 1+(1+1+1)+(4*x.length+1) by omega]
    exact Exec.more (by rfl) t h

theorem visit_exec (k : Bool) (p x s b r : Word) :
    Exec (visit k) (env p (payload x ++ s) b r [])
      (env p s (collect k x b) ((payload x).reverse ++ r) []) (4*x.length+3) := by
  have e : false::((payload x).reverse.tail ++ r) = (payload x).reverse ++ r := by
    suffices h : ∃ l, (payload x).reverse = false::l by
      obtain ⟨l,a⟩ := h
      rw [a]; rfl
    clear p s b r
    induction x with
    | nil => exact ⟨[],rfl⟩
    | cons a x ih =>
      obtain ⟨l,h⟩ := ih
      rw [payload,List.reverse_cons,List.reverse_cons,h]
      exact ⟨_,rfl⟩
  rw [← e,show 4*x.length+3 = 1+(4*x.length+1)+1 by omega]
  exact Exec.seq (scan_exec k p x s b r) (take_exec false false _ _ _ _)

theorem visit_empty (k : Bool) (p b r : Word) :
    Exec (visit k) (env p [] b r []) (env p [] b r []) 3 := by
  refine Exec.seq (y := 1) (Exec.stop (b := live) (s := env p [] b r []) (by rfl)) ?_
  convert Exec.act (takeBit false) (env p [] b r []) using 1
  funext i; cases i <;> rfl

end GraphCounts.While.Reader
