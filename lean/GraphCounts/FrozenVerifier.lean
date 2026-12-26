import GraphCounts.TapeCollapse

/-! A unary verifier need only preserve its control state after
halting. Freeze its tape and head as well, without changing acceptance. -/
namespace GraphCounts.VerifierSim
open While While.Head Multi Binary Tableau Tableau.Tape
open Tableau.Tape.GridClause.Layout.Joint.Source.Certificate
variable {A Q : Type} (V : UnaryVerifier A Q)
noncomputable section
open scoped Classical

def frozenRule : Rule A Q where
  state := V.rule.state
  write q a := if V.halt q then a else V.rule.write q a
  move q a := if V.halt q then .stay else V.rule.move q a

def asMachine : Transducer A Q where
  rule := frozenRule V
  start := V.start
  symbol b := V.codec (b,none)
  distinct h := by have := V.codec.injective h; simp at this
  output _ := none
  halt := V.halt
  frozen q h a := ⟨V.absorbing _ h _,by simp [frozenRule,h]⟩

theorem agree (tape : ℕ → A) (t : ℕ) :
    let u := infiniteRun V.rule V.start tape t
    let v := infiniteRun (frozenRule V) V.start tape t
    v.state = u.state ∧ (v = u ∨ V.halt u.state) := by
  induction t with
  | zero => exact ⟨rfl,Or.inl rfl⟩
  | succ t ih =>
    let u := infiniteRun V.rule V.start tape t
    let v := infiniteRun (frozenRule V) V.start tape t
    change v.state = u.state ∧ (v = u ∨ V.halt u.state) at ih
    change (Tableau.Tape.step shift (frozenRule V) v).state = (Tableau.Tape.step shift V.rule u).state ∧
      (Tableau.Tape.step shift (frozenRule V) v = Tableau.Tape.step shift V.rule u ∨ V.halt (Tableau.Tape.step shift V.rule u).state)
    by_cases h : V.halt u.state
    · have e : V.halt v.state := ih.1.symm ▸ h
      have g : (Tableau.Tape.step shift V.rule u).state = u.state := V.absorbing _ h _
      have k : Tableau.Tape.step shift (frozenRule V) v = v := Head.frozen (asMachine V) v e
      rw [g,k]
      exact ⟨ih.1,Or.inr h⟩
    · rw [ih.2.resolve_right h]
      exact ⟨rfl,Or.inl (by simp [Tableau.Tape.step,frozenRule,h])⟩

def accepts (n : ℕ) (w : Fin (V.length n) → Bool) :=
  Unary.Accepts V.rule V.start V.halt V.codec n (V.length n) V.accept w

theorem finished (n : ℕ) (w : Fin (V.length n) → Bool) :
    let x := Unary.initial V.codec n _ w
    let v := infiniteRun (frozenRule V) V.start x (V.time n)
    V.halt v.state ∧ (V.accept v.state ↔ accepts V n w) := by
  let x := Unary.initial V.codec n _ w
  obtain ⟨k,hk,h⟩ := V.finishes n w
  dsimp only
  rw [(agree V x (V.time n)).1,stable_state V.rule V.start x V.halt V.absorbing h hk]
  refine ⟨h,fun ok => ⟨k,h,ok⟩,?_⟩
  rintro ⟨i,s,a⟩
  rcases le_total i k with g|g
  · rw [stable_state V.rule V.start x V.halt V.absorbing s g]
    exact a
  · rw [← stable_state V.rule V.start x V.halt V.absorbing h g]
    exact a

def encode (c : WordTape.Cell) := V.codec (c.1.isSome,c.2)

theorem input_eq (n : ℕ) (w : Fin (V.length n) → Bool) :
    (fun i => encode V ((Call.unary n)[i]?,(List.ofFn w)[i]?)) =
      Unary.initial V.codec n _ w := by
  funext i
  simp [encode,Call.unary,List.getElem?_replicate,List.getElem?_ofFn,Unary.initial,put]
  split <;> simp_all

end
end GraphCounts.VerifierSim
