import GraphCounts.StackDepth

/-! A semi-infinite tape with its scanned symbol held in the finite
control. The two lists exclude the head, so moving, writing and updating
the control will require just one simultaneous stack action. -/
namespace GraphCounts.While.Head
open Tableau.Tape
variable {A Q : Type}

structure Local (A Q : Type) where
  left : List A
  cur : A
  right : List A
  q : Q

def read (b : A) (s : List A) (i : ℕ) := s[i]?.getD b

def decode (b : A) (z : Local A Q) : Config ℕ A Q :=
  ⟨read b (z.left.reverse ++ z.cur::z.right),z.left.length,z.q⟩

def slide (b : A) (l : List A) (a : A) (r : List A) (q : Q) : Direction → Local A Q
  | .stay => ⟨l,a,r,q⟩
  | .left => match l with
    | [] => ⟨[],a,r,q⟩
    | u::t => ⟨t,u,a::r,q⟩
  | .right => ⟨a::l,r.headD b,r.tail,q⟩

def advance (b : A) (m : Rule A Q) (z : Local A Q) :=
  slide b z.left (m.write z.q z.cur) z.right (m.state z.q z.cur) (m.move z.q z.cur)

theorem read_append_blank (b : A) (s : List A) : read b (s ++ [b]) = read b s := by
  funext i
  unfold read
  by_cases h : i < s.length
  · rw [List.getElem?_append_left h]
  rw [List.getElem?_append_right (by omega),List.getElem?_eq_none (by omega : s.length ≤ i)]
  cases i-s.length <;> rfl

theorem slide_eq (b : A) (l : List A) (a : A) (r : List A) (q : Q) (d : Direction) :
    decode b (slide b l a r q d) =
      ⟨read b (l.reverse ++ a::r),shift d l.length,q⟩ := by
  cases d with
  | stay => rfl
  | left => cases l <;> simp [slide,decode,shift]
  | right =>
    cases r with
    | cons => simp [slide,decode,shift]
    | nil =>
      simp only [slide,decode,shift,List.headD_nil,List.tail_nil,List.length_cons]
      rw [read_append_blank,List.reverse_cons]

theorem read_at (b : A) (l : List A) (a : A) (r : List A) :
    read b (l.reverse ++ a::r) l.length = a := by
  simp [read]

theorem edit (b : A) (l : List A) (a c : A) (r : List A) (i : ℕ) :
    read b (l.reverse ++ c::r) i =
      if i = l.length then c else read b (l.reverse ++ a::r) i := by
  split
  · next e => rw [e,read_at]
  · next e =>
    unfold read
    by_cases h : i < l.reverse.length
    · rw [List.getElem?_append_left h,List.getElem?_append_left h]
    · rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega)]
      rw [List.length_reverse]
      generalize he : i-l.length = n
      cases n with
      | zero => simp only [List.length_reverse] at h; omega
      | succ => rfl

theorem decode_step (b : A) (m : Rule A Q) (z : Local A Q) :
    decode b (advance b m z) = Tableau.Tape.step shift m (decode b z) := by
  rw [advance,slide_eq]; simp only [Tableau.Tape.step,decode,read_at]
  congr 1
  funext i
  exact edit _ _ _ _ _ _

end GraphCounts.While.Head
