import GraphCounts.FamilyCall

/-! Descend through a finite index set and prepend words of variable
length. Each invocation starts with the same outer parameters. -/
namespace GraphCounts.While.Batch
open Multi Binary Call
variable {I : Type}

abbrev All (I : Type) := Ports I ⊕ Unit
abbrev CodeAll (I : Type) := Code (All I) Bool

def store (n : ℕ) (s : Data I) (b a : Word) : Data (All I) :=
  Space.join (ready n s b) (fun _ => a)

def live : Test (All I) Bool := fun w => (w (.inl (.inl (.inl false)))).isSome

def decrease : Act (All I) Bool := fun _ i => match i with
  | .inl (.inl (.inl false)) => .pop
  | _ => .idle

theorem decrease_exec (n : ℕ) (s : Data I) (a : Word) :
    Exec (.act decrease) (store (n+1) s [] a) (store n s [] a) 1 := by
  convert Exec.act decrease (store (n+1) s [] a) using 1
  funext j; rcases j with ((((b|i)|i))|i)
  · cases b <;> rfl
  · rfl
  · rfl
  · rfl

variable [DecidableEq I]

def deposit : CodeAll I :=
  (Move.pair (Sum.inl (.inl (.inl true)) : All I) (.inr ()) (by simp)).lift (Move.move false)

theorem deposit_exec (n : ℕ) (s : Data I) (b a : Word) :
    Exec deposit (store n s b.reverse a) (store n s [] (b ++ a)) (2*b.length+1) := by
  have h := Move.reverse_exec b.reverse a
  rw [List.reverse_reverse,List.length_reverse] at h
  unfold deposit
  refine Wiring.call _ h ?_ ?_
  · funext i; cases i <;> rfl
  · funext j; rcases j with (((b|i)|i)|i)
    · cases b <;> rfl
    · rfl
    · rfl
    · cases i; rfl

variable [Fintype I] (p : Code I Bool) (src : I → Option Bool) (o : I)

def body : CodeAll I :=
  .seq (.act decrease) (.seq ((Space.left (Ports I) Unit).lift (invoke p src o)) deposit)

def loop : CodeAll I := .loop live (body p src o)

omit [DecidableEq I] [Fintype I] in
def Returns (s : Data I) (t n : ℕ) (x : Word) :=
  ∃ v, Within p (merge s (unaryData src n)) v t ∧ v o = x

theorem body_exec (n r t : ℕ) (s : Data I) (a x : Word)
    (hs : Fits s r) (hn : n ≤ r) (h : Returns p src o s t n x) :
    Within (body p src o) (store (n+1) s [] a) (store n s [] (x ++ a))
      (16*r+5*t+14) := by
  obtain ⟨v,e,rfl⟩ := h
  obtain ⟨k,b,u⟩ := invoke_exec p src o n r t s v hs hn e
  obtain ⟨j,d,c⟩ := e
  have f : Fits (merge s (unaryData src n)) (2*r) := by
    intro i
    rw [merge,List.length_append]
    have := unary_fits src n i
    have := hs i
    omega
  have l := d.fits f o
  have m := Space.run_left b (fun _ : Unit => a)
  exact ((decrease_exec _ _ _).within.seq
    (m.within.seq (deposit_exec n s (v o) a).within)).weaken (by omega)

def chunks {n : ℕ} (f : Fin n → Word) := (List.ofFn f).flatten

theorem chunks_succ {n : ℕ} (f : Fin (n+1) → Word) :
    chunks f = chunks (fun i : Fin n => f i.castSucc) ++ f (Fin.last n) := by
  rw [chunks,List.ofFn_succ']
  simp [chunks]

theorem loop_exec {n : ℕ} (r t : ℕ) (s : Data I) (a : Word) (f : Fin n → Word)
    (hs : Fits s r) (hn : n ≤ r) (h : ∀ i, Returns p src o s t i.val (f i)) :
    Within (loop p src o) (store n s [] a) (store 0 s [] (chunks f ++ a))
      (n*(16*r+5*t+15)+1) := by
  induction n generalizing a with
  | zero =>
    rw [zero_mul]
    simp only [chunks,List.ofFn_zero,List.flatten_nil,List.nil_append]
    exact (Exec.stop (by rfl)).within
  | succ n ih =>
    have g := body_exec p src o n r t s a (f (Fin.last n)) hs (by omega) (h (Fin.last n))
    have e := ih (f (Fin.last n) ++ a) (fun i => f i.castSucc) (by omega)
      (fun i => h i.castSucc)
    rw [chunks_succ,List.append_assoc,Nat.succ_mul]
    exact (Within.more (b := live) (by rfl) g e).weaken (by omega)

end GraphCounts.While.Batch
