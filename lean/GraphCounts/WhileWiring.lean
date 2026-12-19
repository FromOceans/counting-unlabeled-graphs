import GraphCounts.WhileTape

/-! Inlining a program into a larger bank of stacks. The routing table
is explicit so that the resulting code remains executable. -/
namespace GraphCounts.While
open Multi

structure Wiring (I J : Type) where
  pick : I → J
  route : J → Option I
  left : ∀ i, route (pick i) = some i
  right : ∀ j i, route j = some i → pick i = j

namespace Wiring
variable {I J A : Type} (w : Wiring I J)

def fill {B : Type} (outer : J → B) (inner : I → B) : J → B :=
  fun j => match w.route j with
  | some i => inner i
  | none => outer j

theorem pick_fill {B : Type} (s : J → B) (t : I → B) (i : I) :
    w.fill s t (w.pick i) = t i := by simp [fill,w.left]

theorem fill_pick {B : Type} (s : J → B) :
    w.fill s (s ∘ w.pick) = s := by
  funext j
  unfold fill
  cases e : w.route j with
  | none => rfl
  | some i => simp [w.right j i e]

def test (b : Test I A) : Test J A := fun v => b (v ∘ w.pick)

def action (f : Act I A) : Act J A :=
  fun v => w.fill idle (f (v ∘ w.pick))

def lift : Code I A → Code J A
  | .act f => .act (w.action f)
  | .seq p q => .seq (lift p) (lift q)
  | .branch b p q => .branch (w.test b) (lift p) (lift q)
  | .loop b p => .loop (w.test b) (lift p)

theorem tops (s : Stacks J A) (t : Stacks I A) :
    column (w.fill s t) 0 ∘ w.pick = column t 0 := by
  funext i
  simp [column,pick_fill]

theorem apply_fill (f : Act I A) (s : Stacks J A) (t : Stacks I A) :
    update (w.action f (column (w.fill s t) 0)) (w.fill s t) =
      w.fill s (update (f (column t 0)) t) := by
  simp only [action,tops]
  funext j
  simp only [update,fill]
  cases w.route j <;> rfl

theorem frame (s : Stacks J A) {p : Code I A} {t u : Stacks I A} {n : ℕ}
    (h : Exec p t u n) : Exec (w.lift p) (w.fill s t) (w.fill s u) n := by
  induction h with
  | act f t =>
    rw [← apply_fill]
    exact Exec.act _ _
  | seq _ _ a b => exact Exec.seq a b
  | yes e _ a => exact Exec.yes (by rw [test,tops,e]) a
  | no e _ a => exact Exec.no (by rw [test,tops,e]) a
  | stop e => exact Exec.stop (by rw [test,tops,e])
  | more e _ _ a b => exact Exec.more (by rw [test,tops,e]) a b

theorem call {s r : Stacks J A} {p : Code I A} {t u : Stacks I A} {n : ℕ}
    (h : Exec p t u n) (hs : s ∘ w.pick = t) (hr : w.fill s u = r) :
    Exec (w.lift p) s r n := by
  have a := w.frame s h
  rw [← hs,w.fill_pick,hr] at a
  exact a

end Wiring
end GraphCounts.While
