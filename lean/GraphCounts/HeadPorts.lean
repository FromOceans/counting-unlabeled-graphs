import GraphCounts.HeadTape
import GraphCounts.RipplePorts

/-! Encode a finite alphabet by parallel Boolean tracks. One marker
per possible control pair holds the state and the scanned symbol. -/
namespace GraphCounts.While.Head
open Multi Binary Arith
variable {A Q : Type}

inductive Port (A Q : Type)
  | l (a : A)
  | r (a : A)
  | reg (q : Q) (a : A)
  | out
  deriving Fintype, DecidableEq

abbrev Data (A Q : Type) := Stacks (Port A Q) Bool
abbrev Tops (A Q : Type) := Column (Port A Q) Bool

noncomputable section
open scoped Classical

def one {B : Type} (fallback : B) (w : B → Option Bool) :=
  if h : ∃ b, w b = some true then Classical.choose h else fallback

theorem one_eq {B : Type} (fallback x : B) (w : B → Option Bool)
    (h : ∀ b, w b = some true ↔ x = b) : one fallback w = x := by
  have e : ∃ b, w b = some true := ⟨x,(h x).mpr rfl⟩
  rw [one,dif_pos e]
  exact ((h _).mp (Classical.choose_spec e)).symm

def line (s : List A) (a : A) : Word := s.map (fun b => decide (b = a))

def mark (u v : Q × A) := decide (u = v)

def bank (z : Local A Q) (o : Word) : Data A Q
  | .l a => line z.left a
  | .r a => line z.right a
  | .reg q a => latch (mark (z.q,z.cur) (q,a))
  | .out => o

def control (d : Q × A) (w : Tops A Q) :=
  one d (fun u => w (.reg u.1 u.2))

def top (b : A) (w : A → Option Bool) := one b w

theorem control_eq (d : Q × A) (z : Local A Q) (o : Word) :
    control d (column (bank z o) 0) = (z.q,z.cur) := by
  apply one_eq
  rintro ⟨q,a⟩
  simp [column,bank,mark,latch]
  split <;> simp_all

theorem top_eq (b : A) (s : List A) :
    top b (fun a => (line s a)[0]?) = s.headD b := by
  cases s with
  | nil => simp [top,one,line]
  | cons a s =>
    apply one_eq
    intro x
    simp [line]

theorem present_eq (b : A) (s : List A) :
    ((line s b)[0]?).isSome = !s.isEmpty := by cases s <;> rfl

def changeReg (w : Tops A Q) (u : Q × A) (q : Q) (a : A) :=
  change (w (.reg q a)).isSome (mark u (q,a))

theorem changeReg_eq (z : Local A Q) (o : Word) (u : Q × A) (q : Q) (a : A) :
    applyAction (changeReg (column (bank z o) 0) u q a) (bank z o (.reg q a)) =
      latch (mark u (q,a)) := by
  have h (c : Bool) : ((latch c)[0]?).isSome = c := by cases c <;> rfl
  simp only [changeReg,column,bank,h,change_eq]

end
end GraphCounts.While.Head
