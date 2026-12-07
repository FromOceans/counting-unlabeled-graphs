import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Quotient
import Mathlib.SetTheory.Cardinal.Finite

/-! Simple undirected graphs and the permutation sum. No cycle-index formula is assumed. -/
namespace GraphCounts
noncomputable section
open Equiv MulAction

/-- A two-element subset is an unordered pair of distinct vertices. -/
abbrev Edge (n : ℕ) := {s : Finset (Fin n) // s.card = 2}
abbrev PermN (n : ℕ) := Perm (Fin n)
abbrev Graph (n : ℕ) := Edge n → Bool
variable {n : ℕ}

def move (p : PermN n) (e : Edge n) : Edge n :=
  ⟨e.val.map p.toEmbedding, (Finset.card_map _).trans e.property⟩

@[simp] theorem move_one (e : Edge n) : move 1 e = e := by
  apply Subtype.ext
  change e.val.map (Function.Embedding.refl _) = e.val
  simp

theorem move_mul (p q : PermN n) (e : Edge n) :
    move (p * q) e = move p (move q e) := by
  apply Subtype.ext
  change e.val.map _ = (e.val.map _).map _
  rw [Finset.map_map]
  rfl

@[simp] theorem move_inv (p : PermN n) (e : Edge n) :
    move p⁻¹ (move p e) = e := by rw [← move_mul, inv_mul_cancel, move_one]

@[simp] theorem move_inv' (p : PermN n) (e : Edge n) :
    move p (move p⁻¹ e) = e := by rw [← move_mul, mul_inv_cancel, move_one]

/-- Pull back the edge indicator along the inverse vertex permutation. -/
instance relabel (n : ℕ) : MulAction (PermN n) (Graph n) where
  smul p G e := G (move p⁻¹ e)
  one_smul G := by change (fun e => G (move (1 : PermN n)⁻¹ e)) = G; simp
  mul_smul p q G := by
    change (fun e => G (move (p*q)⁻¹ e)) = (fun e => G (move q⁻¹ (move p⁻¹ e)))
    simp only [mul_inv_rev, move_mul]

abbrev Unlabeled (n : ℕ) := Quotient (orbitRel (PermN n) (Graph n))
def a (n : ℕ) := Nat.card (Unlabeled n)

theorem iso_iff (G H : Graph n) :
    (Quotient.mk (orbitRel (PermN n) (Graph n)) G =
      Quotient.mk (orbitRel (PermN n) (Graph n)) H) ↔
    ∃ p : PermN n, ∀ e : Edge n, G (move p e) = H e := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := (Quotient.exact h : G ∈ orbit (PermN n) H)
    refine ⟨p, fun e => ?_⟩
    rw [← hp]
    change H (move p⁻¹ (move p e)) = H e
    simp
  · rintro ⟨p, hp⟩
    apply Quotient.sound
    change ∃ q : PermN n, q • H = G
    refine ⟨p, ?_⟩
    funext e
    change H (move p⁻¹ e) = G e
    rw [← hp, move_inv']

/-- Equivalence closure of one step on unordered edges. -/
def step (p : PermN n) (x y : Edge n) : Prop := move p x = y
abbrev EdgeOrbit (p : PermN n) := Quotient (Relation.EqvGen.setoid (step p))
def E (p : PermN n) : ℕ := Nat.card (EdgeOrbit p)
abbrev Fixed (p : PermN n) := ↥(fixedBy (Graph n) p)

theorem constant_on_orbits (p : PermN n) (G : Fixed p)
    (x y : Edge n) (h : Relation.EqvGen (step p) x y) : G.val x = G.val y := by
  induction h with
  | rel x y h =>
    change move p x = y at h
    subst y
    have he := congrFun (mem_fixedBy.mp G.property) (move p x)
    change G.val (move p⁻¹ (move p x)) = G.val (move p x) at he
    simpa using he
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih jk => exact ih.trans jk

def fixedEquiv (p : PermN n) : Fixed p ≃ (EdgeOrbit p → Bool) where
  toFun G := Quotient.lift G.val (constant_on_orbits p G)
  invFun f := ⟨fun e => f (Quotient.mk _ e), by
    apply mem_fixedBy.mpr
    funext e
    change f (Quotient.mk _ (move p⁻¹ e)) = f (Quotient.mk _ e)
    apply congrArg f
    apply Quotient.sound
    exact Relation.EqvGen.rel _ _ (move_inv' p e)⟩
  left_inv _ := by apply Subtype.ext; rfl
  right_inv _ := by funext q; exact Quotient.inductionOn q (fun _ => rfl)

theorem fixed_card (p : PermN n) : Nat.card (Fixed p) = 2 ^ E p := by
  rw [Nat.card_congr (fixedEquiv p), Nat.card_fun]
  simp [E]

abbrev Witness (n : ℕ) := Σ p : PermN n, Fixed p

/-- Labeled graph-automorphism pairs count every isomorphism class exactly n! times. -/
theorem witness_card (n : ℕ) : Nat.card (Witness n) = n.factorial * a n := by
  rw [Nat.card_congr (sigmaFixedByEquivOrbitsProdGroup (PermN n) (Graph n)),
      Nat.card_prod, Nat.mul_comm]
  have h : Nat.card (PermN n) = n.factorial := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  rw [h]
  rfl

/-- Equation (1), permutation form. -/
theorem burnside (n : ℕ) : n.factorial * a n = ∑ p : PermN n, 2 ^ E p := by
  rw [← witness_card, Nat.card_sigma]
  exact Finset.sum_congr rfl (fun p _ => fixed_card p)

end
end GraphCounts
