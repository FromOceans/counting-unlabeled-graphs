import GraphCounts.WhileTrim

/-! The borrow survives the entire return pass. On underflow the
temporary word is discarded. Both branches have identical latency. -/
namespace GraphCounts.While.Arith
open Multi Binary

def discard : Act Port Bool := fun _ i => match i with
  | .tmp => .pop
  | _ => .idle

def erase : Program := .loop hasTmp (.act discard)

theorem erase_exec (x : Word) :
    Exec erase (data [] [] x true []) (data [] [] [] true []) (2*x.length+1) := by
  induction x with
  | nil => exact Exec.stop (by rfl)
  | cons a x ih =>
    have h := Exec.act discard (data [] [] (a::x) true [])
    have e : update (discard (column (data [] [] (a::x) true []) 0))
        (data [] [] (a::x) true []) = data [] [] x true [] := by
      funext i; cases i <;> rfl
    rw [e] at h
    rw [List.length_cons,show 2*(x.length+1)+1 = 1+1+(2*x.length+1) by omega]
    exact Exec.more (by rfl) h ih

def reset : Act Port Bool := fun _ i => match i with
  | .carry => .pop
  | _ => .idle

def finishSub : Program := .seq
  (.branch (fun v => (v .carry).isSome) erase normalize) (.act reset)

theorem finishSub_exec (x : Word) (c : Bool) :
    Exec finishSub (data [] [] x.reverse c [])
      (data [] [] [] false (trim (if c then [] else x))) (2*x.length+4) := by
  have h (o : Word) : Exec (.act reset) (data [] [] [] c o) (data [] [] [] false o) 1 := by
    have t := Exec.act reset (data [] [] [] c o)
    convert t using 1
    funext i; cases i <;> cases c <;> rfl
  rw [show 2*x.length+4 = 1+(1+(2*x.length+1))+1 by omega]
  cases c
  · exact Exec.seq (Exec.no (by rfl) (normalize_exec x)) (h _)
  · have t := erase_exec x.reverse
    rw [List.length_reverse] at t
    exact Exec.seq (Exec.yes (by rfl) t) (h _)

def sub : Program := .seq (loopBits true) finishSub

theorem sub_exec (x y : Word) :
    Exec sub (data x y [] false []) (data [] [] [] false (value x - value y).bits)
      (4*max x.length y.length+6) := by
  have a := loopBits_exec true x y [] false []
  simp only [List.append_nil] at a
  have b := finishSub_exec (diff x y).1 (diff x y).2
  change Exec finishSub _ (data [] [] [] false (trim (minus x y))) _ at b
  rw [trim_eq,minus_val,diff_len] at b
  rw [show 4*max x.length y.length+6 =
    1+(2*max x.length y.length+1)+(2*max x.length y.length+4) by omega]
  exact Exec.seq a b

end GraphCounts.While.Arith
