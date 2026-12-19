import GraphCounts.CallFan
import GraphCounts.RowRipple

/-! Pop every work stack in parallel, keeping a reversed copy of the
answer. The number of iterations is at most the previous depth bound. -/
namespace GraphCounts.While.Call
open Multi Binary
variable {I : Type} [Fintype I]

def busy : Test (Port I) Bool := fun w => decide (∃ i : I, (w (.inr i)).isSome = true)

def sweep (o : I) : Act (Port I) Bool := fun w i => match i with
  | .inl false => .idle
  | .inl true => Row.save (w (.inr o))
  | .inr _ => .pop

def clear (o : I) : Prog I := .loop busy (.act (sweep o))

theorem idle_iff (x y : Word) (s : Stacks I Bool) :
    busy (column (frame x y s) 0) = false ↔ s = blank I := by
  simp only [busy,decide_eq_false_iff_not,not_exists,column,frame]
  constructor
  · intro h
    funext i
    have a := h i
    cases e : s i with
    | nil => rfl
    | cons => simp [e] at a
  · rintro rfl i
    simp [blank]

omit [Fintype I] in
theorem sweep_exec (o : I) (x y : Word) (s : Stacks I Bool) :
    Exec (.act (sweep o)) (frame x y s)
      (frame x (Row.pile (s o) y) (fun i => (s i).tail)) 1 := by
  convert Exec.act (sweep o) (frame x y s) using 1
  funext i
  rcases i with (b|i)
  · cases b <;> rfl
  · rfl

theorem clear_exec (o : I) (x y : Word) (s : Stacks I Bool) (n : ℕ) (h : Fits s n) :
    Within (clear o) (frame x y s)
      (frame x ((s o).reverse ++ y) (blank I)) (2*n+1) := by
  induction n generalizing s y with
  | zero =>
    have e : s = blank I := by
      funext i
      exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (h i))
    subst s
    exact (Exec.stop ((idle_iff _ _ _).mpr rfl)).within
  | succ n ih =>
    by_cases e : s = blank I
    · subst s
      exact (Exec.stop ((idle_iff _ _ _).mpr rfl)).within.weaken (by omega)
    have a : busy (column (frame x y s) 0) = true :=
      Bool.eq_true_of_not_eq_false (fun z => e ((idle_iff _ _ _).mp z))
    have b := ih (Row.pile (s o) y) (fun i => (s i).tail)
      (by intro i; rw [List.length_tail]; have := h i; omega)
    rw [Row.pile_tail] at b
    rw [show 2*(n+1)+1 = 1+1+(2*n+1) by omega]
    exact Within.more a (sweep_exec o x y s).within b

def invoke (p : Code I Bool) (src : I → Option Bool) (o : I) : Prog I :=
  .seq (setup src) (.seq ((Space.right Bool I).lift p) (clear o))

theorem invoke_exec {p : Code I Bool} {src : I → Option Bool} {o : I}
    {f : ℕ → Word} {T : ℕ → ℕ} (h : Realizes p src o f T) (n : ℕ) :
    Within (invoke p src o) (frame (unary n) [] (blank I))
      (frame (unary n) (f n).reverse (blank I)) (6*n+3*T n+6) := by
  obtain ⟨s,k,e,b,w⟩ := h n
  have c := clear_exec o (unary n) [] s (n+k) (e.fits (unary_fits src n))
  rw [List.append_nil,w] at c
  exact ((setup_exec src n).within.seq ((run e (unary n) []).within.seq c)).weaken (by omega)

end GraphCounts.While.Call
