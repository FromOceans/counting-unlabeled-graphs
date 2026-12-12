import GraphCounts.CertificateOracle

/-! Agreement with a semi-infinite tape up to a known time bound. A head
starting at zero cannot cross the right edge during the simulated steps. -/
namespace GraphCounts.Tableau.Tape
open GridClause.Layout.Joint.Source.Certificate
variable {A Q : Type} {d : ℕ}

def shift : Direction → ℕ → ℕ
  | .left, x => x - 1
  | .stay, x => x
  | .right, x => x + 1

theorem shift_le (u : Direction) (x : ℕ) : shift u x ≤ x+1 := by
  cases u <;> simp [shift]
  omega

theorem shift_agree (u : Direction) (x : Fin (d+1)) (hx : x.val < d) :
    (shiftRank u x).val = shift u x.val := by
  cases u <;> simp [shiftRank,shift,Nat.min_eq_left hx]

def Agree (b : Config (Fin (d+1)) A Q) (u : Config ℕ A Q) :=
  b.head.val = u.head ∧ b.state = u.state ∧ ∀ i, b.tape i = u.tape i.val

variable (r : Rule A Q)

theorem agree_step (b : Config (Fin (d+1)) A Q) (u : Config ℕ A Q)
    (a : Agree b u) (h : u.head < d) :
    Agree (step shiftRank r b) (step shift r u) := by
  obtain ⟨head,state,tape⟩ := a
  have lt := head.trans_lt h
  refine ⟨?_,?_,?_⟩
  · simp only [step,shift_agree _ _ lt,state,tape,head]
  · simp only [step,state,tape,head]
  · intro i
    simp only [step,state,tape,Fin.ext_iff,head]

variable (start : Q) (input : ℕ → A)
def infiniteRun (t : ℕ) :=
  run (step shift r) (⟨input,0,start⟩ : Config ℕ A Q) t

theorem head_le (t : ℕ) : (infiniteRun r start input t).head ≤ t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih => exact (shift_le _ _).trans (Nat.succ_le_succ ih)

theorem agree_run (t : ℕ) (ht : t ≤ d) :
    Agree (run (step shiftRank r)
      (⟨fun i => input i.val,0,start⟩ : Config (Fin (d+1)) A Q) t)
      (infiniteRun r start input t) := by
  induction t with
  | zero => exact ⟨rfl,rfl,fun _ => rfl⟩
  | succ t ih =>
    exact agree_step r _ _ (ih (Nat.le_of_succ_le ht))
      (lt_of_le_of_lt (head_le r start input t) ht)

variable (halt : Q → Prop)

def Absorbing := ∀ q, halt q → ∀ a, r.state q a = q

theorem stable_state (h : Absorbing r halt) {t : ℕ}
    (done : halt (infiniteRun r start input t).state) (hd : t ≤ d) :
    (infiniteRun r start input d).state = (infiniteRun r start input t).state := by
  induction d,hd using Nat.le_induction with
  | base => rfl
  | succ k _ ih =>
    change r.state (infiniteRun r start input k).state _ = _
    rw [ih,h _ done]

namespace Unary
open Mark.Joint
variable (c : Codec A) (n q : ℕ) (accept : Q → Prop)

def initial (w : Fin q → Bool) : ℕ → A := fun i => c (put n w i)

def Accepts (w : Fin q → Bool) :=
  ∃ t, halt (infiniteRun r start (initial c n q w) t).state ∧
    accept (infiniteRun r start (initial c n q w) t).state

def Finishes (d : ℕ) := ∀ w : Fin q → Bool,
  ∃ t ≤ d, halt (infiniteRun r start (initial c n q w) t).state

theorem accepts_iff (h : Absorbing r halt) (done : Finishes r start halt c n q d)
    (w : Fin q → Bool) :
    Accepts r start halt c n q accept w ↔
    accept (run (step shiftRank r) (⟨tape c n d w,0,start⟩ : Config _ A Q) d).state := by
  let a := initial c n q w
  obtain ⟨t,ht,hh⟩ := done w
  have eq := (agree_run (d := d) r start a d le_rfl).2.1
  change _ ↔ accept (run (step shiftRank r)
    (⟨fun i => a i.val,0,start⟩ : Config (Fin (d+1)) A Q) d).state
  rw [eq,stable_state r start a halt h hh ht]
  constructor
  · rintro ⟨k,hk,ok⟩
    rcases le_total k t with e | e
    · rw [stable_state r start a halt h hk e]
      exact ok
    · rw [← stable_state r start a halt h hh e]
      exact ok
  · exact fun ok => ⟨t,hh,ok⟩

noncomputable def count := Nat.card {w : Fin q → Bool // Accepts r start halt c n q accept w}

theorem count_eq (h : Absorbing r halt) (done : Finishes r start halt c n q d) :
    count r start halt c n q accept = Nat.card (Winners c n q start accept r d) :=
  Nat.card_congr (Equiv.subtypeEquivRight (accepts_iff r start halt c n q accept h done))

end Unary
end GraphCounts.Tableau.Tape
