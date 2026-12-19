import GraphCounts.RowRound

/-! Shift the current remainder or partial product, then execute a row.
The order of the summands differs from Binary.times. -/
namespace GraphCounts.While.Row
open Multi Binary Arith

theorem ripple_swap (x y : Word) (c : Bool) :
    ripple false (align x y) c = ripple false (align y x) c := by
  generalize eq : max x.length y.length = n
  induction n generalizing x y c with
  | zero =>
    have ex : x = [] := List.length_eq_zero_iff.mp (by omega)
    have ey : y = [] := List.length_eq_zero_iff.mp (by omega)
    subst x y
    rfl
  | succ n ih =>
    obtain ⟨_,e,l⟩ := align_step (x := x) (y := y) (by omega)
    obtain ⟨_,f,_⟩ := align_step (x := y) (y := x) (by omega)
    have s (a b : Bool) : rowBit a b c = rowBit b a c ∧
        flag false a b c = flag false b a c := by
      cases a <;> cases b <;> cases c <;> decide
    simp only [e,f,ripple,ih x.tail y.tail _ (by omega),
      (s (bit x) (bit y)).1,(s (bit x) (bit y)).2]

theorem plus_swap (x y : Word) : plus x y = plus y x := by
  simp only [plus,ripple_swap x y]

def pull (d : Bool) : Act Slot Bool := fun w i => match i with
  | .input => .pop
  | .r => .push (d && (w .input).getD false)
  | _ => .idle

theorem pull_exec (d b : Bool) (x y r q : Word) :
    Exec (.act (pull d)) (ready (b::x) y r q) (ready x y ((d && b)::r) q) 1 := by
  convert Exec.act (pull d) (ready (b::x) y r q) using 1
  funext i; cases i <;> rfl

def body (d : Bool) : Prog :=
  if d then .seq (.act (pull true)) trial
  else .branch (fun w => (w .input).getD false)
    (.seq (.act (pull false)) addRow) (.act (pull false))

def result (d : Bool) (x y : Word) : Word × Word :=
  if d then long x y else ([],times x y)

def checkpoint (d : Bool) (x y rest : Word) :=
  ready rest y (result d x y).2 (result d x y).1

def latency (d b : Bool) (x y : Word) :=
  let n := max ((result d x y).2.length+1) y.length
  if d then 4*n+8 else if b then 4*n+10 else 2

theorem body_exec (d b : Bool) (x y rest : Word) :
    Exec (body d) (checkpoint d x y (b::rest)) (checkpoint d (b::x) y rest)
      (latency d b x y) := by
  cases d with
  | false =>
    cases b with
    | false => exact Exec.no (by rfl) (pull_exec false false rest y (times x y) [])
    | true =>
      have t := addRow_exec rest y (false::times x y) []
      rw [plus_swap,List.length_cons] at t
      simp only [latency,result,Bool.false_eq_true,if_false,if_true]
      rw [show 4*max ((times x y).length+1) y.length+10 =
        1+(1+1+(4*max ((times x y).length+1) y.length+7)) by omega]
      exact Exec.yes (by rfl) (Exec.seq (pull_exec false true rest y (times x y) []) t)
  | true =>
    have t := trial_exec rest y (b::(long x y).2) (long x y).1
    simp only [List.length_cons] at t
    simp only [checkpoint,latency,result,if_true,long]
    rw [show 4*max ((long x y).2.length+1) y.length+8 =
      1+1+(4*max ((long x y).2.length+1) y.length+6) by omega]
    cases h : (diff (b::(long x y).2) y).2 <;>
      simp only [h,Bool.false_eq_true,if_false,if_true,Bool.not_false,Bool.not_true] at t ⊢ <;>
      exact Exec.seq (pull_exec true b rest y (long x y).2 (long x y).1) t

end GraphCounts.While.Row
