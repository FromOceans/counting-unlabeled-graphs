import GraphCounts.ReadOperand

/-! Encode a gate result directly at the head of the serialized store.
The program suffix stays in place throughout the operation. -/
namespace GraphCounts.While.Reader
open Multi Binary Stack

def reverseOut : Prog := (Move.pair Lane.out .buf (by decide)).lift (Move.move false)

def mark (a : Bool) : Act Lane Bool := fun _ i => match i with
  | .mem => .push a
  | _ => .idle

def putBit : Act Lane Bool := fun w i => match i with
  | .buf => .pop
  | .mem => Row.save (w .buf)
  | _ => .idle

def putLoop : Prog :=
  .loop (fun w => (w .buf).isSome) (.seq (.act putBit) (.act (mark true)))

def write : Prog := .seq reverseOut (.seq (.act (mark false)) putLoop)

theorem mark_exec (a : Bool) (p s b : Word) :
    Exec (.act (mark a)) (env p s b [] []) (env p (a::s) b [] []) 1 := by
  convert Exec.act (mark a) (env p s b [] []) using 1
  funext i; cases i <;> rfl

theorem putLoop_exec (p s b x : Word) :
    Exec putLoop (env p (payload x ++ s) b [] [])
      (env p (payload (b.reverse ++ x) ++ s) [] [] []) (4*b.length+1) := by
  induction b generalizing x with
  | nil => exact Exec.stop (by rfl)
  | cons a b ih =>
    let t := payload x ++ s
    have h : Exec (.act putBit) (env p t (a::b) [] []) (env p (a::t) b [] []) 1 := by
      convert Exec.act putBit (env p t (a::b) [] []) using 1
      funext i; cases i <;> rfl
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 4*(b.length+1)+1 = 1+(1+1+1)+(4*b.length+1) by omega]
    exact Exec.more (by rfl) (Exec.seq h (mark_exec true p (a::t) b)) (ih (a::x))

theorem write_exec (p s x : Word) :
    Exec write (env p s [] [] x) (env p (payload x ++ s) [] [] []) (6*x.length+5) := by
  have a := Move.reverse_exec x []
  rw [List.append_nil] at a
  have h : Exec reverseOut (env p s [] [] x) (env p s x.reverse [] []) (2*x.length+1) := by
    unfold reverseOut
    refine Wiring.call _ a ?_ ?_ <;> funext i <;> cases i <;> rfl
  have b := putLoop_exec p s x.reverse []
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at b
  rw [show 6*x.length+5 = 1+(2*x.length+1)+(1+1+(4*x.length+1)) by omega]
  exact Exec.seq h (Exec.seq (mark_exec false p s x.reverse) b)

end GraphCounts.While.Reader
