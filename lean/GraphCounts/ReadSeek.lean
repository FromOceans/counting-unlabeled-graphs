import GraphCounts.ReadPath

/-! The encoded unary address itself controls the loop. Each pair of
address bits pays for one skip. The final delimiter triggers a load. -/
namespace GraphCounts.While.Reader
open Multi Binary Stack

def dropPC : Act Lane Bool := fun _ i => match i with
  | .pc => .pop
  | _ => .idle

theorem drop_exec (a : Bool) (p s b r : Word) :
    Exec (.act dropPC) (env (a::p) s b r []) (env p s b r []) 1 := by
  convert Exec.act dropPC (env (a::p) s b r []) using 1
  funext i; cases i <;> rfl

def another : Test Lane Bool := fun w => (w .pc).getD false

def skip : Prog := .seq (.act dropPC) (.seq (.act dropPC) (visit false))

def lookup : Prog :=
  .seq (.loop another skip) (.seq (.act dropPC) (visit true))

def addressBits (ds : List Unit) := payload (ds.map (fun _ => false))

theorem prepend_skip {s t u : State} {m n : ℕ}
    (yes : another (column s 0) = true) (a : Exec skip s t m) (b : Exec lookup t u n) :
    Exec lookup s u (1+m+n) := by
  unfold lookup at *
  cases b with
  | @seq _ _ _ _ _ i j h e =>
    rw [show 1+m+(1+i+j) = 1+(1+m+i)+j by omega]
    exact Exec.seq (Exec.more yes a h) e

theorem lookup_exec (ds : List Unit) (s : Store) (p r : Word) :
    Exec lookup (env (addressBits ds ++ p) (storeBits s) [] r [])
      (env p (storeBits (remain ds s)) (fetch ds s).reverse ((passed ds s).reverse ++ r) [])
      (6*ds.length+2*(seek ds (storeBits s)).2+5) := by
  induction ds generalizing s r with
  | nil =>
    have e : fetch [] s = top s := by cases s <;> rfl
    rw [e,cost_nil,List.length_nil,show 6*0+2*fee s+5 = 1+1+(1+1+(2*fee s+1)) by omega]
    exact Exec.seq (Exec.stop (by rfl)) (Exec.seq (drop_exec false p (storeBits s) [] r)
      (visit_store true p s r))
  | cons a ds ih =>
    let tail := addressBits ds ++ p
    have h := Exec.seq (drop_exec true (false::tail) (storeBits s) [] r)
      (Exec.seq (drop_exec false tail (storeBits s) [] r) (visit_store false tail s r))
    have b := ih s.tail ((block s).reverse ++ r)
    rw [remain,passed,List.reverse_append,List.append_assoc,fetch_tail,cost_cons,List.length_cons,
      show 6*(ds.length+1)+2*(fee s+(seek ds (storeBits s.tail)).2)+5 =
        1+(1+1+(1+1+(2*fee s+1)))+(6*ds.length+2*(seek ds (storeBits s.tail)).2+5) by omega]
    exact prepend_skip (by rfl) h b

end GraphCounts.While.Reader
