import GraphCounts.InterpreterLoop

/-! The serial charge bounds actual dispatches. This argument uses the
fees for reading both operands, so it does not require the bit traversal
counter itself to dominate the gate latency. -/
namespace GraphCounts.While.VM
open Binary Stack Arithmetic

theorem stop_le (a : Arg) (s : Store) :
    10+Reader.readTime a s ≤ 12*(stopFee a (storeBits s))^2 := by
  have h := Reader.readTime_le a s
  have u : stopFee a (storeBits s) ≤ (stopFee a (storeBits s))^2 := by nlinarith
  unfold stopFee at *
  omega

theorem gate_le (o : Op) (a b : Arg) (s : Store) :
    12+gateTime o a b s ≤ 12*(stepFee o a b (storeBits s))^2 := by
  let f := stepFee o a b (storeBits s)
  let w := width (a.read s) (b.read s)
  have x := Reader.readTime_le a s
  have y := Reader.readTime_le b s
  have h : f = 4+a.space+b.space+2*(load a (storeBits s)).2+2*(load b (storeBits s)).2+
      Binary.work o (a.read s) (b.read s)+(1+2*(answer o a b s).length) := by
    simp only [f,stepFee,answer,(load_spec a s).1,(load_spec b s).1]
  have u : (a.read s).length ≤ a.space+(load a (storeBits s)).2 := by
    cases a with
    | imm x => simp [Arg.read,load,Arg.space]
    | back ds =>
      exact (Reader.fetch_le ds s).trans (Nat.le_add_left _ _)
  have v : (b.read s).length ≤ b.space+(load b (storeBits s)).2 := by
    cases b with
    | imm x => simp [Arg.read,load,Arg.space]
    | back ds =>
      exact (Reader.fetch_le ds s).trans (Nat.le_add_left _ _)
  have p : w+1 ≤ f := by unfold w width; omega
  have t : Row.time o (a.read s) (b.read s) ≤ 12*w^2 := Row.time_le _ _ _
  have k : 12+gateTime o a b s ≤ 6*f+12*w^2 := by unfold gateTime; omega
  apply k.trans
  change _ ≤ 12*f^2
  nlinarith

theorem time_le (p : Program) (s : Store) : time p s ≤ 12*(serialWork p s)^2 := by
  induction p generalizing s with
  | stop a => exact stop_le a s
  | push o a b p ih =>
    rw [time,serialWork]
    apply (Nat.add_le_add (gate_le o a b s) (ih (answer o a b s::s))).trans
    unfold answer
    rw [add_sq]; omega

theorem interpreter_bound (p : Program) (s : Store) :
    Within interpreter (clean p.pack (storeBits s))
      (result (p.eval s) (storeBits (retained p s))) (12*(serialWork p s)^2) :=
  (interpreter_exec p s).within.weaken (time_le p s)

end GraphCounts.While.VM
