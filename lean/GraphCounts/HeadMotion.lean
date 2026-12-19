import GraphCounts.HeadPorts

/-! One action performs a tape transition. A left move at the origin
updates the symbol without pushing onto the right stack. -/
namespace GraphCounts.While.Head
open Multi Binary Tableau.Tape
variable {A Q : Type}
noncomputable section
open scoped Classical

def set (w : Tops A Q) (q : Q) (a : A) (l r : A → Action Bool) : Command (Port A Q) Bool
  | .reg u b => changeReg w (q,a) u b
  | .l b => l b
  | .r b => r b
  | .out => .idle

def push (a b : A) : Action Bool := .push (decide (a = b))
def pop (_ : A) : Action Bool := .pop
def keep (_ : A) : Action Bool := .idle

def motion (b : A) (w : Tops A Q) (q : Q) (a : A) : Direction → Command (Port A Q) Bool
  | .stay => set w q a keep keep
  | .left =>
    if (w (.l b)).isSome then set w q (top b (fun x => w (.l x))) pop (push a)
    else set w q a keep keep
  | .right => set w q (top b (fun x => w (.r x))) (push a) pop

theorem set_eq (z : Local A Q) (o : Word) (q : Q) (a : A)
    (l r : A → Action Bool) (x y : List A)
    (hl : ∀ b, applyAction (l b) (line z.left b) = line x b)
    (hr : ∀ b, applyAction (r b) (line z.right b) = line y b) :
    update (set (column (bank z o) 0) q a l r) (bank z o) = bank ⟨x,a,y,q⟩ o := by
  funext i
  cases i with
  | l b => exact hl b
  | r b => exact hr b
  | reg u c => exact changeReg_eq z o (q,a) u c
  | out => rfl

theorem pop_eq (s : List A) (a : A) : applyAction (pop a) (line s a) = line s.tail a := by
  cases s <;> rfl

theorem motion_eq (b : A) (z : Local A Q) (o : Word) (q : Q) (a : A) (d : Direction) :
    update (motion b (column (bank z o) 0) q a d) (bank z o) =
      bank (slide b z.left a z.right q d) o := by
  cases d with
  | stay => exact set_eq _ _ _ _ _ _ _ _ (fun _ => rfl) (fun _ => rfl)
  | right =>
    have e : top b (fun x => column (bank z o) 0 (.r x)) = z.right.headD b :=
      top_eq _ _
    rw [motion,e,slide]
    exact set_eq _ _ _ _ _ _ _ _ (fun _ => rfl) (pop_eq _)
  | left =>
    obtain ⟨l,c,r,u⟩ := z
    cases l with
    | nil => exact set_eq _ _ _ _ keep keep _ _ (fun _ => rfl) (fun _ => rfl)
    | cons v l =>
      have e : top b (fun x => column (bank (⟨v::l,c,r,u⟩ : Local A Q) o) 0 (.l x)) = v :=
        top_eq b (v::l)
      rw [motion,if_pos (by rfl),e,slide]
      exact set_eq _ _ _ _ _ _ _ _ (fun _ => rfl) (fun _ => rfl)

def tick (b : A) (d : Q) (m : Rule A Q) : Act (Port A Q) Bool := fun w =>
  let u := control (d,b) w
  motion b w (m.state u.1 u.2) (m.write u.1 u.2) (m.move u.1 u.2)

theorem tick_exec (b : A) (d : Q) (m : Rule A Q) (z : Local A Q) (o : Word) :
    Exec (.act (tick b d m)) (bank z o) (bank (advance b m z) o) 1 := by
  have h := Exec.act (tick b d m) (bank z o)
  have e : update (tick b d m (column (bank z o) 0)) (bank z o) =
      bank (advance b m z) o := by simp only [tick,control_eq,motion_eq,advance]
  rw [e] at h
  exact h

end
end GraphCounts.While.Head
