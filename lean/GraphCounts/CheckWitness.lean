import GraphCounts.TruthTable
import GraphCounts.StackReduction

/-! A bounded test on a unary input and a certificate yields a unary
counting function. The compilation preserves the witness bit for bit. -/
namespace GraphCounts.While.Params
open Multi Binary Mark.Joint Call

abbrev Instance (q : ℕ → ℕ) := (n : ℕ) × (Fin (q n) → Bool)

def certificates {q : ℕ → ℕ} (h : NatPolynomial q) : Params (Instance q) where
  Var := Bool
  arg z b := if b then List.ofFn z.2 else unary z.1
  size z := z.1
  cap n := n + q n
  poly := NatPolynomial.var.add h
  bounded z b := by cases b <;> simp [unary]

def certSource : Option Bool → Source Bool
  | none => .empty
  | some false => .unary true
  | some true => .certificate id

theorem cert_count {q : ℕ → ℕ} (h : NatPolynomial q) {P : Instance q → Prop}
    (a : (certificates h).Checks P) :
    UnaryCounting (fun n => Nat.card {w : Fin (q n) → Bool // P ⟨n,w⟩}) := by
  classical
  obtain ⟨f,⟨I,_,p,src,o,T,ht,e⟩,ok⟩ := a
  let read : Test I Bool := fun v => (v o).isSome
  let s : I → Source Bool := fun i => certSource (src i)
  have z (n : ℕ) (w : Fin (q n) → Bool) :
      (advance (machine p read))^[T n+1] (Multi.start s n w (boot p)) =
        (⟨exit p (decide (0 < f ⟨n,w⟩)), Classical.choose (e ⟨n,w⟩)⟩ :
          State I Bool (Control p)) := by
    have d := Classical.choose_spec (e ⟨n,w⟩)
    obtain ⟨k,x,b⟩ := d.1
    have g : Multi.start s n w (boot p) =
        (⟨boot p,(certificates h).initial src ⟨n,w⟩⟩ : State I Bool (Control p)) := by
      unfold Multi.start
      congr 1
      funext i
      change I → Option Bool at src
      unfold s initial
      cases src i with
      | none => rfl
      | some j => cases j <;> rfl
    rw [g,compile_le _ _ x (show k ≤ T n from b)]
    congr 2
    simp [read,Multi.column,d.2,unary,List.getElem?_replicate]
    split <;> simp_all only [decide_true,decide_false,Option.isSome_some,Option.isSome_none]
  let V : Verifier I Bool (Control p) :=
    ⟨machine p read,s,boot p,q,fun n => T n+1,h,ht.add (.const 1),by
      intro n w
      rw [z]
      rfl⟩
  have eq : V.count = fun n => Nat.card {w : Fin (q n) → Bool // P ⟨n,w⟩} := by
    funext n
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro w
    change ((advance (machine p read))^[T n+1] (Multi.start s n w (boot p))).control.2 = true ↔ _
    rw [z]
    exact decide_eq_true_iff.trans (ok _)
  rw [← eq]
  exact V.unary

end GraphCounts.While.Params
