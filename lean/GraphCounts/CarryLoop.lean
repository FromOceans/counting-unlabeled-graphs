import GraphCounts.CarrySetup

/-! A bounded loop with one persistent word. The source words are
restored after each call and the temporary banks are cleared. -/
namespace GraphCounts.While.Carry
open Multi Binary Call Batch
variable {I : Type}

def live : Test (Ports I) Bool := fun v => (v (.inl (.inl false))).isSome

def dec : Act (Ports I) Bool := fun _ i => match i with
  | .inl (.inl false) => .pop
  | _ => .idle

theorem dec_exec (n : ℕ) (s : Data I) (w : Word) :
    Exec (.act dec) (ready (n+1) s w) (ready n s w) 1 := by
  convert Exec.act dec (ready (n+1) s w) using 1
  funext i
  rcases i with ((b|i)|i)
  · cases b <;> rfl
  · rfl
  · rfl

variable (p : Code I Bool) (src : I → Option Bool) (mask : I → Bool) (o : I)

def startData (n : ℕ) (s : Data I) (w : Word) :=
  merge s (work src n (copies mask w))

def Step (s : Data I) (r t n : ℕ) (w v : Word) :=
  w.length ≤ r ∧ ∃ z, Within p (startData src mask n s w) z t ∧ z o = v

variable [Fintype I]

def round : Batch.Prog I :=
  let l := Space.left (Call.Port I) (Bool × I)
  .seq (.act dec) (.seq (l.lift (.seq (spread mask) (setup src))) (.seq duplicate
    (l.lift (.seq ((Space.right Bool I).lift p) (clear o)))))

theorem round_exec {s : Data I} {r t n : ℕ} {w v : Word}
    (hs : Fits s r) (hn : n ≤ r) (h : Step p src mask o s r t n w v) :
    Within (round p src mask o) (ready (n+1) s w.reverse) (ready n s v.reverse)
      (16*r+3*t+16) := by
  obtain ⟨hw,z,⟨k,e,b⟩,rfl⟩ := h
  have f : Fits (startData src mask n s w) (3*r) := by
    intro i
    have h₀ := hs i
    have h₁ := unary_fits src n i
    simp only [startData,work,merge,copies,List.length_append]
    split
    · omega
    · rw [List.length_nil]; omega
  have c := clear_exec o (unary n) [] z (3*r+k) (e.fits f)
  rw [List.append_nil] at c
  have d := (run e (unary n) []).within.seq c
  have a := Exec.seq (spread_exec mask (unary n) w) (setup_keep src n _)
  have g := Batch.extend a.within s
  exact ((dec_exec _ _ _).within.seq (g.seq
    ((duplicate_exec _ _ _ _ r hs).seq (Batch.extend d s)))).weaken (by omega)

def loop : Batch.Prog I := .loop live (round p src mask o)

theorem loop_exec {s : Data I} {r t n : ℕ} (w : ℕ → Word)
    (hs : Fits s r) (hn : n ≤ r)
    (h : ∀ i < n, Step p src mask o s r t i (w (i+1)) (w i)) :
    Within (loop p src mask o) (ready n s (w n).reverse) (ready 0 s (w 0).reverse)
      (n*(16*r+3*t+17)+1) := by
  induction n with
  | zero => rw [zero_mul]; exact (Exec.stop rfl).within
  | succ n ih =>
    have a := round_exec p src mask o hs (by omega : n ≤ r) (h n (by omega))
    have b := ih (by omega) (fun i hi => h i (by omega))
    rw [Nat.succ_mul]
    exact (Within.more (b := live) rfl a b).weaken (by omega)

end GraphCounts.While.Carry
