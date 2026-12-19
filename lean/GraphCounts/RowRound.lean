import GraphCounts.RowReturn

/-! One nontrivial multiplication row and one division row. The
trial subtraction also computes the quotient bit. -/
namespace GraphCounts.While.Row
open Multi Binary

def high : Act Slot Bool := fun w i => match i with
  | .tmp => .push (w .c).isSome
  | .c => .pop
  | _ => .idle

def addRow : Prog := .seq (forward false) (.seq (.act high) (back false))

theorem addRow_exec (x y r q : Word) :
    Exec addRow (ready x y r q) (ready x y (plus r y) q)
      (4*max r.length y.length+7) := by
  let z := ripple false (align r y) false
  let s := bank x [] [] q z.1.reverse y.reverse r.reverse z.2
  have h := Exec.act high s
  have e : update (high (column s 0)) s =
      bank x [] [] q (plus r y).reverse y.reverse r.reverse false := by
    simp only [plus,List.reverse_append,List.reverse_singleton,List.singleton_append]
    change _ = bank x [] [] q (z.2::z.1.reverse) y.reverse r.reverse false
    unfold s
    funext i
    cases i <;> cases v : z.2 <;> rfl
  rw [e] at h
  have b := back_exec false x y r q (plus r y)
    (by rw [plus_len]; omega) (by rw [plus_len]; omega)
  rw [plus_len] at b
  rw [show 4*max r.length y.length+7 =
    1+(2*max r.length y.length+1)+(1+1+(2*(max r.length y.length+1)+1)) by omega]
  exact Exec.seq (forward_exec false x y r q) (Exec.seq h b)

def recordBit : Act Slot Bool := fun w i => match i with
  | .q => .push (!(w .c).isSome)
  | .c => .pop
  | _ => .idle

def commit (k : Bool) : Prog := .seq (.act recordBit) (back k)

def choose : Prog :=
  .branch (fun w => (w .c).isSome) (commit true) (commit false)

theorem choose_exec (x y r q t : Word) (k : Bool)
    (hy : y.length ≤ t.length) (hr : r.length ≤ t.length) :
    Exec choose (bank x [] [] q t.reverse y.reverse r.reverse k)
      (ready x y (if k then r else t) ((!k)::q)) (2*t.length+4) := by
  have h := Exec.act recordBit (bank x [] [] q t.reverse y.reverse r.reverse k)
  have e : update (recordBit (column (bank x [] [] q t.reverse y.reverse r.reverse k) 0))
      (bank x [] [] q t.reverse y.reverse r.reverse k) =
        bank x [] [] ((!k)::q) t.reverse y.reverse r.reverse false := by
    funext i; cases i <;> cases k <;> rfl
  rw [e] at h
  have b := Exec.seq h (back_exec k x y r ((!k)::q) t hy hr)
  rw [show 2*t.length+4 = 1+(1+1+(2*t.length+1)) by omega]
  cases k
  · exact Exec.no (by rfl) b
  · exact Exec.yes (by rfl) b

def trial : Prog := .seq (forward true) choose

theorem trial_exec (x y r q : Word) :
    let z := diff r y
    Exec trial (ready x y r q) (ready x y (if z.2 then r else z.1) ((!z.2)::q))
      (4*max r.length y.length+6) := by
  have h := choose_exec x y r q (diff r y).1 (diff r y).2
    (by rw [diff_len]; omega) (by rw [diff_len]; omega)
  rw [diff_len] at h
  rw [show 4*max r.length y.length+6 =
    1+(2*max r.length y.length+1)+(2*max r.length y.length+4) by omega]
  exact Exec.seq (forward_exec true x y r q) h

end GraphCounts.While.Row
