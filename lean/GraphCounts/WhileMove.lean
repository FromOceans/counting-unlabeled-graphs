import GraphCounts.WhileWiring

/-! Two-stack primitives for moving and normalizing a word. -/
namespace GraphCounts.While.Move
open Multi Binary

def pair {I : Type} [DecidableEq I] (i j : I) (h : i ≠ j) : Wiring Bool I where
  pick b := if b then j else i
  route k := if k = i then some false else if k = j then some true else none
  left b := by cases b <;> simp [Ne.symm h]
  right k b e := by
    split_ifs at e <;> simp_all

def words (x y : Word) : Stacks Bool Bool := fun b => if b then y else x

def shift (norm : Bool) : Act Bool Bool := fun w b =>
  let a := (w false).getD false
  if b then
    if !norm || a || (w true).isSome then .push a else .idle
  else .pop

def move (norm : Bool) : Code Bool Bool :=
  .loop (fun w => (w false).isSome) (.act (shift norm))

def canon (norm : Bool) (x : Word) := if norm then trim x else x

theorem shift_eq (k a : Bool) (x y : Word) :
    let s := words (a::x) (canon k y)
    update (shift k (column s 0)) s = words x (canon k (a::y)) := by
  dsimp only
  cases k
  · funext b; cases b <;> rfl
  · simp only [canon,if_true,trim]
    cases h : trim y <;> cases a <;> funext b <;> cases b <;> rfl

theorem move_aux (k : Bool) (x y : Word) :
    Exec (move k) (words x (canon k y)) (words [] (canon k (x.reverse ++ y)))
      (2*x.length+1) := by
  induction x generalizing y with
  | nil => exact Exec.stop (by rfl)
  | cons a x ih =>
    have h := Exec.act (shift k) (words (a::x) (canon k y))
    rw [shift_eq] at h
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 2*(x.length+1)+1 = 1+1+(2*x.length+1) by omega]
    exact Exec.more (by rfl) h (ih (a::y))

theorem reverse_exec (x y : Word) :
    Exec (move false) (words x y) (words [] (x.reverse ++ y)) (2*x.length+1) :=
  move_aux false x y

theorem normalize_exec (x : Word) :
    Exec (move true) (words x.reverse []) (words [] (trim x)) (2*x.length+1) := by
  have h := move_aux true x.reverse []
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at h
  exact h

end GraphCounts.While.Move
