import GraphCounts.RowRipple

/-! A return pass restores the divisor or multiplicand and either
commits the result or rolls back a failed trial subtraction. -/
namespace GraphCounts.While.Row
open Multi Binary

def restore (undo : Bool) : Act Slot Bool := fun w i => match i with
  | .tmp | .sy | .sr => .pop
  | .y => save (w .sy)
  | .r => save (if undo then w .sr else w .tmp)
  | _ => .idle

def back (undo : Bool) : Prog :=
  .loop (fun w => (w .tmp).isSome) (.act (restore undo))

theorem restore_eq (k : Bool) (x y r q t u v : Word) :
    let s := bank x y r q t u v false
    update (restore k (column s 0)) s =
      bank x (pile u y) (pile (if k then v else t) r) q t.tail u.tail v.tail false := by
  dsimp only
  funext i
  cases i <;> cases k <;> rfl

theorem back_aux (k : Bool) (x y r q t u v : Word)
    (hu : u.length ≤ t.length) (hv : v.length ≤ t.length) :
    Exec (back k) (bank x y r q t u v false)
      (ready x (u.reverse ++ y) ((if k then v else t).reverse ++ r) q)
      (2*t.length+1) := by
  induction t generalizing y r u v with
  | nil =>
    simp only [List.length_nil,nonpos_iff_eq_zero,List.length_eq_zero_iff] at hu hv
    subst u v
    cases k <;> exact Exec.stop (by rfl)
  | cons a t ih =>
    have f := ih (pile u y) (pile (if k then v else a::t) r) u.tail v.tail
      (by simp only [List.length_tail]; simp only [List.length_cons] at hu; omega)
      (by simp only [List.length_tail]; simp only [List.length_cons] at hv; omega)
    have h := Exec.act (restore k) (bank x y r q (a::t) u v false)
    rw [restore_eq] at h
    rw [List.length_cons,show 2*(t.length+1)+1 = 1+1+(2*t.length+1) by omega]
    refine Exec.more (by rfl) h ?_
    rw [pile_tail] at f
    cases k
    · have e := pile_tail (a::t) r
      simp only [List.tail_cons] at e
      simpa only [Bool.false_eq_true,if_false,e] using f
    · simpa only [if_true,pile_tail] using f

theorem back_exec (k : Bool) (x y r q t : Word)
    (hy : y.length ≤ t.length) (hr : r.length ≤ t.length) :
    Exec (back k) (bank x [] [] q t.reverse y.reverse r.reverse false)
      (ready x y (if k then r else t) q) (2*t.length+1) := by
  have h := back_aux k x [] [] q t.reverse y.reverse r.reverse
    (by simpa using hy) (by simpa using hr)
  cases k <;> simpa only [List.reverse_reverse,List.append_nil,List.length_reverse,
    if_true,Bool.false_eq_true,if_false] using h

end GraphCounts.While.Row
