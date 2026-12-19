import GraphCounts.InterpreterPorts

/-! Decode the header by branching on three successive program bits.
All five operations share one fixed instruction dispatcher. -/
namespace GraphCounts.While.VM
open Multi Binary Stack Arithmetic

def applyGate (o : Op) : Prog :=
  .seq ((io .x).lift Reader.operand)
    (.seq ((io .y).lift Reader.operand)
      (.seq (alu.lift (Row.gate o)) ((io .out).lift Reader.write)))

def answer (o : Op) (a b : Arg) (s : Store) :=
  Binary.run o (a.read s) (b.read s)

def gateTime (o : Op) (a b : Arg) (s : Store) :=
  1+Reader.readTime a s+(1+Reader.readTime b s+
    (1+Row.time o (a.read s) (b.read s)+(6*(answer o a b s).length+5)))

theorem applyGate_exec (o : Op) (a b : Arg) (s : Store) (p : Word) :
    Exec (applyGate o) (clean (a.pack ++ (b.pack ++ p)) (storeBits s))
      (clean p (storeBits (answer o a b s::s))) (gateTime o a b s) :=
  Exec.seq (first_exec a s (b.pack ++ p)) (Exec.seq (second_exec b s p (a.read s))
    (Exec.seq (alu_exec o p (storeBits s) (a.read s) (b.read s))
      (save_exec p (storeBits s) (answer o a b s))))

def pop : Act Port Bool := fun _ i => match i with
  | .inl false => .pop
  | _ => .idle

def test : Test Port Bool := fun w => (w (.inl false)).getD false

theorem pop_exec (a : Bool) (p s : Word) :
    Exec (.act pop) (clean (a::p) s) (clean p s) 1 := by
  convert Exec.act pop (clean (a::p) s) using 1
  funext i; rcases i with (b|i)
  · cases b <;> rfl
  · rfl

def node (lo hi : Prog) : Prog :=
  .branch test (.seq (.act pop) hi) (.seq (.act pop) lo)

theorem node_exec (lo hi : Prog) (a : Bool) (p s : Word) {t : State} {n : ℕ}
    (h : Exec (if a then hi else lo) (clean p s) t n) :
    Exec (node lo hi) (clean (a::p) s) t (3+n) := by
  rw [show 3+n = 1+(1+1+n) by omega]
  cases a
  · exact Exec.no (by rfl) (Exec.seq (pop_exec false p s) h)
  · exact Exec.yes (by rfl) (Exec.seq (pop_exec true p s) h)

def decode : Prog :=
  let m := node (applyGate .mod) (applyGate .mod)
  node (node (node (applyGate .add) (applyGate .sub))
    (node (applyGate .mul) (applyGate .div))) (node m m)

theorem decode_exec (o : Op) (a b : Arg) (s : Store) (p : Word) :
    Exec decode (clean (tag o ++ (a.pack ++ (b.pack ++ p))) (storeBits s))
      (clean p (storeBits (answer o a b s::s))) (9+gateTime o a b s) := by
  rw [show 9+gateTime o a b s = 3+(3+(3+gateTime o a b s)) by omega]
  cases o <;> simp only [decode,tag,List.cons_append,List.nil_append] <;>
    apply node_exec <;> apply node_exec <;> apply node_exec <;> exact applyGate_exec _ _ _ _ _

end GraphCounts.While.VM
