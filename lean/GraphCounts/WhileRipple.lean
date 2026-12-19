import GraphCounts.RipplePorts

/-! Exact dispatch count for a ripple pass over unequal-length words. -/
namespace GraphCounts.While.Arith
open Multi Binary

theorem loopBits_exec (sub : Bool) (x y t : Word) (c : Bool) (o : Word) :
    let z := ripple sub (align x y) c
    Exec (loopBits sub) (data x y t c o) (data [] [] (z.1.reverse ++ t) z.2 o)
      (2*max x.length y.length+1) := by
  generalize eq : max x.length y.length = n
  induction n generalizing x y t c with
  | zero =>
    have ex : x = [] := List.length_eq_zero_iff.mp (by omega)
    have ey : y = [] := List.length_eq_zero_iff.mp (by omega)
    subst x y
    exact Exec.stop (by rfl)
  | succ n ih =>
    obtain ⟨a,b,d⟩ := align_step (x := x) (y := y) (by omega)
    have e : live (column (data x y t c o) 0) = true := a
    have f := ih x.tail y.tail (rowBit (bit x) (bit y) c::t)
      (flag sub (bit x) (bit y) c) (by omega)
    have u := Exec.act (tick sub) (data x y t c o)
    rw [tick_eq] at u
    simp only [b,ripple,List.reverse_cons,List.append_assoc,List.singleton_append]
    rw [show 2*(n+1)+1 = 1+1+(2*n+1) by omega]
    exact Exec.more e u f

def finishAdd : Act Port Bool := fun v i => match i with
  | .tmp => .push (v .carry).isSome
  | .carry => .pop
  | _ => .idle

def rawAdd : Program := .seq (loopBits false) (.act finishAdd)

theorem rawAdd_exec (x y : Word) :
    Exec rawAdd (data x y [] false []) (data [] [] (plus x y).reverse false [])
      (2*max x.length y.length+3) := by
  have h := loopBits_exec false x y [] false []
  let z := ripple false (align x y) false
  have a := Exec.act finishAdd (data [] [] z.1.reverse z.2 [])
  have e : update (finishAdd (column (data [] [] z.1.reverse z.2 []) 0))
      (data [] [] z.1.reverse z.2 []) = data [] [] (plus x y).reverse false [] := by
    simp only [plus,List.reverse_append,List.reverse_singleton,List.singleton_append]
    change _ = data [] [] (z.2::z.1.reverse) false []
    funext i
    cases i <;> cases v : z.2 <;> rfl
  rw [e] at a
  simp only [List.append_nil] at h
  rw [show 2*max x.length y.length+3 = 1+(2*max x.length y.length+1)+1 by omega]
  exact Exec.seq h a

end GraphCounts.While.Arith
