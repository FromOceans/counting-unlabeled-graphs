import GraphCounts.TapeActions

/-! The phase register stores only a state and a fixed number of symbols
and directions. Its size is independent of input and running time. -/
namespace GraphCounts.Many
variable {I A Q : Type} (M : Machine I A Q)

def controller : Phase I A Q → Multi.Column (Sides I) A → Phase I A Q
  | .ready q,v =>
    let r := read M.blank v true
    .second (M.next q r) (M.move q r) (M.write q r) (read M.blank v false)
  | .second q d _ l,_ => .third q d l
  | .third q _ _,_ => .ready q

def commands : Phase I A Q → Multi.Column (Sides I) A → Multi.Command (Sides I) A
  | .ready q,v => remove (M.move q (read M.blank v true))
  | .second _ d w _,_ => place d w
  | .third _ d l,_ => promote d l

def stackMachine : Multi.Machine (Sides I) A (Phase I A Q) where
  next := controller M
  cmd := commands M
  done := fun
    | .ready q => M.done q
    | _ => false
  accept := fun
    | .ready q => M.accept q
    | _ => false

def packed (q : Q) (z : I → Zipper A) : Multi.State (Sides I) A (Phase I A Q) :=
  ⟨.ready q,split z⟩

theorem three_steps (q : Q) (z : I → Zipper A) (h : M.done q = false) :
    (Multi.advance (stackMachine M))^[3] (packed q z) =
      packed (M.next q (tops M z)) (nextZ M q z) := by
  simp only [Function.iterate_succ_apply,Function.iterate_zero_apply,Multi.advance,
    packed,stackMachine,h,Bool.false_eq_true,if_false,controller,commands,tops_eq,
    neighbor_eq,rounds,nextZ]

theorem freeze (q : Q) (z : I → Zipper A) (h : M.done q = true) :
    Multi.advance (stackMachine M) (packed q z) = packed q z := by
  simp [Multi.advance,packed,stackMachine,h]

theorem simulation (q : Q) (z : I → Zipper A) (t : ℕ) :
    ((Multi.advance (stackMachine M))^[3*t] (packed q z)).control =
      Phase.ready (((advance M)^[t] (unpack M q z)).control) := by
  induction t generalizing q z with
  | zero => rfl
  | succ t ih =>
    cases h : M.done q with
    | false =>
      rw [Nat.mul_succ,Function.iterate_add_apply,three_steps _ _ _ h,ih,
        Function.iterate_succ_apply (advance M),unpack_step _ _ _ h]
    | true =>
      have a : advance M (unpack M q z) = unpack M q z := by simp [advance,unpack,h]
      rw [Function.iterate_fixed (freeze _ _ _ h),Function.iterate_fixed a]
      rfl

end GraphCounts.Many
