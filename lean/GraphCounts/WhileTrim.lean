import GraphCounts.WhileRipple

/-! Consume a reversed temporary result, skipping high zero bits until
the first one. The output is canonical, including for a zero result. -/
namespace GraphCounts.While.Arith
open Multi Binary

def transfer : Act Port Bool := fun v i => match i with
  | .tmp => .pop
  | .out =>
    let b := (v .tmp).getD false
    if b || (v .out).isSome then .push b else .idle
  | _ => .idle

def hasTmp : Test Port Bool := fun v => (v .tmp).isSome
def normalize : Program := .loop hasTmp (.act transfer)

theorem transfer_eq (a : Bool) (x y : Word) :
    let s := data [] [] (a::x) false (trim y)
    update (transfer (column s 0)) s = data [] [] x false (trim (a::y)) := by
  dsimp only
  rw [trim]
  cases e : trim y <;> cases a <;> funext i <;> cases i <;> rfl

theorem normalize_aux (x y : Word) :
    Exec normalize (data [] [] x false (trim y))
      (data [] [] [] false (trim (x.reverse++y))) (2*x.length+1) := by
  induction x generalizing y with
  | nil => exact Exec.stop (by rfl)
  | cons a x ih =>
    have t := Exec.act transfer (data [] [] (a::x) false (trim y))
    rw [transfer_eq] at t
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 2*(x.length+1)+1 = 1+1+(2*x.length+1) by omega]
    exact Exec.more (by rfl) t (ih (a::y))

theorem normalize_exec (x : Word) :
    Exec normalize (data [] [] x.reverse false []) (data [] [] [] false (trim x))
      (2*x.length+1) := by
  simpa only [List.reverse_reverse,List.append_nil,List.length_reverse] using
    normalize_aux x.reverse []

def add : Program := .seq rawAdd normalize

theorem add_exec (x y : Word) :
    Exec add (data x y [] false []) (data [] [] [] false (value x + value y).bits)
      (4*max x.length y.length+7) := by
  have t := Exec.seq (rawAdd_exec x y) (normalize_exec (plus x y))
  rw [trim_eq,plus_val,plus_len] at t
  rw [show 4*max x.length y.length+7 =
    1+(2*max x.length y.length+3)+(2*(max x.length y.length+1)+1) by omega]
  exact t

end GraphCounts.While.Arith
