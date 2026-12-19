import GraphCounts.ReadSeek
import GraphCounts.WhileMove

/-! Decode a literal or fetch a previous value. The remaining program
and the original serialized store are returned unchanged. -/
namespace GraphCounts.While.Reader
open Multi Binary Stack

def literalBit : Act Lane Bool := fun w i => match i with
  | .pc => .pop
  | .buf => Row.save (w .pc)
  | _ => .idle

def literal : Prog :=
  .seq (.loop another (.seq (.act dropPC) (.act literalBit))) (.act dropPC)

theorem literal_aux (x p s b : Word) :
    Exec (.loop another (.seq (.act dropPC) (.act literalBit)))
      (env (payload x ++ p) s b [] []) (env (false::p) s (x.reverse ++ b) [] [])
      (4*x.length+1) := by
  induction x generalizing b with
  | nil => exact Exec.stop (by rfl)
  | cons a x ih =>
    let t := payload x ++ p
    have h : Exec (.act literalBit) (env (a::t) s b [] []) (env t s (a::b) [] []) 1 := by
      convert Exec.act literalBit (env (a::t) s b [] []) using 1
      funext i; cases i <;> rfl
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 4*(x.length+1)+1 = 1+(1+1+1)+(4*x.length+1) by omega]
    exact Exec.more (by rfl) (Exec.seq (drop_exec true (a::t) s b []) h) (ih (a::b))

theorem literal_exec (x p s : Word) :
    Exec literal (env (payload x ++ p) s [] [] []) (env p s x.reverse [] []) (4*x.length+3) := by
  have h := literal_aux x p s []
  rw [List.append_nil] at h
  rw [show 4*x.length+3 = 1+(4*x.length+1)+1 by omega]
  exact Exec.seq h (drop_exec false p s x.reverse [])

def restore : Prog := (Move.pair Lane.mirror .mem (by decide)).lift (Move.move false)
def deliver : Prog := (Move.pair Lane.buf .out (by decide)).lift (Move.move false)

theorem restore_exec (p s b r : Word) :
    Exec restore (env p s b r.reverse []) (env p (r ++ s) b [] []) (2*r.length+1) := by
  have h := Move.reverse_exec r.reverse s
  rw [List.reverse_reverse,List.length_reverse] at h
  unfold restore
  refine Wiring.call _ h ?_ ?_ <;> funext i <;> cases i <;> rfl

theorem deliver_exec (p s x : Word) :
    Exec deliver (env p s x.reverse [] []) (env p s [] [] x) (2*x.length+1) := by
  have h := Move.reverse_exec x.reverse []
  rw [List.reverse_reverse,List.length_reverse,List.append_nil] at h
  unfold deliver
  refine Wiring.call _ h ?_ ?_ <;> funext i <;> cases i <;> rfl

def operand : Prog := .seq
  (.branch another (.seq (.act dropPC) (.seq lookup restore)) (.seq (.act dropPC) literal))
  deliver

def readTime : Arg → Store → ℕ
  | .imm x,_ => 6*x.length+8
  | .back ds,s => 6*ds.length+2*(seek ds (storeBits s)).2+2*(passed ds s).length+
      2*(fetch ds s).length+12

theorem operand_exec (a : Arg) (s : Store) (p : Word) :
    Exec operand (env (a.pack ++ p) (storeBits s) [] [] [])
      (env p (storeBits s) [] [] (a.read s)) (readTime a s) := by
  cases a with
  | imm x =>
    have h := Exec.seq (drop_exec false (payload x ++ p) (storeBits s) [] [])
      (literal_exec x p (storeBits s))
    rw [readTime,show 6*x.length+8 = 1+(1+(1+1+(4*x.length+3)))+(2*x.length+1) by omega]
    exact Exec.seq (Exec.no (by rfl) h) (deliver_exec _ _ _)
  | back ds =>
    have h := lookup_exec ds s p []
    rw [List.append_nil] at h
    have g := restore_exec p (storeBits (remain ds s)) (fetch ds s).reverse (passed ds s)
    rw [split_store] at g
    have e := Exec.seq (drop_exec true (addressBits ds ++ p) (storeBits s) [] []) (Exec.seq h g)
    rw [readTime,show 6*ds.length+2*(seek ds (storeBits s)).2+2*(passed ds s).length+
      2*(fetch ds s).length+12 = 1+(1+(1+1+(1+(6*ds.length+2*(seek ds (storeBits s)).2+5)+
        (2*(passed ds s).length+1))))+(2*(fetch ds s).length+1) by omega]
    exact Exec.seq (Exec.yes (by rfl) e) (deliver_exec _ _ _)

theorem fetch_le (ds : List Unit) (s : Store) :
    (fetch ds s).length ≤ (seek ds (storeBits s)).2 := by
  induction ds generalizing s with
  | nil =>
    rw [cost_nil,fee]
    have e : fetch [] s = top s := by cases s <;> rfl
    rw [e]; omega
  | cons a ds ih =>
    rw [fetch_tail,cost_cons]
    exact (ih s.tail).trans (Nat.le_add_left _ _)

theorem readTime_le (a : Arg) (s : Store) :
    readTime a s + (a.read s).length ≤ 6*(a.space+2*(load a (storeBits s)).2) := by
  cases a with
  | imm x => simp only [readTime,Arg.read,Arg.space,load]; omega
  | back ds =>
    have := passed_le ds s
    have := fetch_le ds s
    simp only [readTime,Arg.read,Arg.space,load]
    omega

end GraphCounts.While.Reader
