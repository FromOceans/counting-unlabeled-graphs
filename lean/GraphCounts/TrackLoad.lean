import GraphCounts.WordTracks

/-! Decode both tracks in lockstep. A missing cell on either track is
read as none until the other track is exhausted. -/
namespace GraphCounts.WordTape
open While While.Head Multi Binary
variable {A Q : Type}
noncomputable section
open scoped Classical

def rows (Q : Type) (l r : List A) : Data A Q
  | .l a => line l a
  | .r a => line r a
  | _ => []

def put (enc : Cell → A) : Act (Call.Port (Head.Port A Q)) Bool := fun v i =>
  match i with
  | .inl _ => .pop
  | .inr (.l a) => .push (decide (enc (v (.inl false),v (.inl true)) = a))
  | _ => .idle

def load (enc : Cell → A) : Call.Prog (Head.Port A Q) := .loop Two.live (.act (put enc))

theorem put_exec (enc : Cell → A) (x y : Word) (l : List A) :
    Exec (.act (put enc)) (Call.frame x y (rows Q l []))
      (Call.frame x.tail y.tail (rows Q (enc (x[0]?,y[0]?) :: l) [])) 1 := by
  convert Exec.act (put enc) (Call.frame x y (rows Q l [])) using 1
  funext i
  rcases i with (b|j)
  · cases b <;> rfl
  · cases j <;> rfl

theorem load_exec (Q : Type) (enc : Cell → A) (n : ℕ) (x y : Word)
    (a : x.length ≤ n) (b : y.length ≤ n) (l : List A) :
    ∃ s : List A, s.length ≤ n ∧
      (∀ i, read (enc (none,none)) s i = enc (x[i]?,y[i]?)) ∧
      Within (load enc) (Call.frame x y (rows Q l []))
        (Call.frame [] [] (rows Q (s.reverse ++ l) [])) (2*n+1) := by
  induction n generalizing x y l with
  | zero =>
    have e := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero a)
    have f := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero b)
    subst x y
    exact ⟨[],le_rfl,fun _ => by simp [Head.read],(Exec.stop rfl).within⟩
  | succ n ih =>
    by_cases h : x = [] ∧ y = []
    · obtain ⟨rfl,rfl⟩ := h
      exact ⟨[],Nat.zero_le _,fun _ => by simp [Head.read],(Exec.stop rfl).within.weaken (by omega)⟩
    have u : Two.live (column (Call.frame x y (rows Q l [])) 0) = true := by
      cases x <;> cases y <;> first | rfl | exact False.elim (h ⟨rfl,rfl⟩)
    let c := enc (x[0]?,y[0]?)
    obtain ⟨s,bnd,d,t⟩ := ih x.tail y.tail (by rw [List.length_tail]; omega)
      (by rw [List.length_tail]; omega) (c::l)
    refine ⟨c::s,by simpa using bnd,?_,?_⟩
    · intro i
      cases i with
      | zero => rfl
      | succ i => simpa only [List.getElem?_tail] using d i
    · rw [List.reverse_cons,List.append_assoc,List.singleton_append]
      exact (Within.more u (put_exec enc x y l).within t).weaken (by omega)

def transfer : Act (Head.Port A Q) Bool := fun v i => match i with
  | .l _ => .pop
  | .r a => .push ((v (.l a)).getD false)
  | _ => .idle

def rewind (b : A) : Code (Head.Port A Q) Bool :=
  .loop (fun v => (v (.l b)).isSome) (.act transfer)

theorem rewind_exec (Q : Type) (b : A) (l r : List A) :
    Exec (rewind b) (rows Q l r) (rows Q [] (l.reverse ++ r)) (2*l.length+1) := by
  induction l generalizing r with
  | nil => exact Exec.stop rfl
  | cons a l ih =>
    have h : Exec (.act transfer) (rows Q (a::l) r) (rows Q l (a::r)) 1 := by
      convert Exec.act transfer (rows Q (a::l) r) using 1
      funext j
      cases j <;> rfl
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 2*(l.length+1)+1 = 1+1+(2*l.length+1) by omega]
    exact Exec.more rfl h (ih _)

end
end GraphCounts.WordTape
