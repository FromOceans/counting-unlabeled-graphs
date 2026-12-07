import GraphCounts.Layers

namespace GraphCounts
noncomputable section
open Finset MulAction
variable {n : ℕ}

instance edgeAction (n : ℕ) : MulAction (PermN n) (Edge n) where
  smul := move
  one_smul := move_one
  mul_smul := move_mul

theorem step_orbit {G X : Type} [Group G] [MulAction G X] (p : G) :
    Relation.EqvGen.setoid (fun x y : X => p • x = y) =
    orbitRel (Subgroup.zpowers p) X := by
  letI : Setoid X := orbitRel (Subgroup.zpowers p) X
  apply Setoid.ext
  intro x y
  constructor
  · intro h
    change Relation.EqvGen (fun x y : X => p • x = y) x y at h
    induction h with
    | rel a b h =>
      apply Setoid.symm
      exact ⟨⟨p, Subgroup.mem_zpowers p⟩, h⟩
    | refl => exact Setoid.refl _
    | symm _ _ _ h => exact Setoid.symm h
    | trans _ _ _ _ _ h k => exact Setoid.trans h k
  · rintro ⟨⟨q,hq⟩,rfl⟩
    obtain ⟨k,rfl⟩ := Subgroup.mem_zpowers_iff.mp hq
    let r := fun a b : X => p • a = b
    change Relation.EqvGen r ((p ^ k) • y) y
    apply zpow_induction_left (P := fun g : G => Relation.EqvGen r (g • y) y)
    · rw [one_smul]; exact .refl _
    · intro g ih
      rw [mul_smul]
      exact .trans _ _ _ (.symm _ _ (.rel _ _ rfl)) ih
    · intro g ih
      rw [mul_smul]
      exact .trans _ _ _ (.rel _ _ (smul_inv_smul p (g • y))) ih

abbrev Cyc (p : PermN n) := ↥(Subgroup.zpowers p)
def moved (p : PermN n) : Finset (Fin n) := univ.filter (fun x => p x ≠ x)
def stays (p : PermN n) : Finset (Fin n) := univ.filter (fun x => p x = x)
def stable (p : PermN n) : Finset (Edge n) := univ.filter (fun e => move p e = e)

theorem moving_split (p : PermN n) : (moved p).card + (stays p).card = n := by
  have he : moved p = (stays p)ᶜ := by ext; simp [moved, stays]
  have h := (stays p).card_le_univ
  rw [he, card_compl, Nat.sub_add_cancel h, Fintype.card_fin]

theorem avg_fixed {G X : Type} [Group G] [MulAction G X] [Fintype G] [Finite X] :
    (∑ g : G, Nat.card (fixedBy X g)) =
      Nat.card (Quotient (orbitRel G X)) * Fintype.card G := by
  rw [← Nat.card_sigma, Nat.card_congr (sigmaFixedByEquivOrbitsProdGroup G X),
    Nat.card_prod, Nat.card_eq_fintype_card (α := G)]

theorem avg_edges (p : PermN n) :
    (∑ q : Cyc p, (stable q.val).card) = E p * Fintype.card (Cyc p) := by
  have he : E p = Nat.card (Quotient (orbitRel (Cyc p) (Edge n))) := by
    unfold E EdgeOrbit step
    exact congrArg (fun s : Setoid (Edge n) => Nat.card (Quotient s))
      (step_orbit (X := Edge n) p)
  rw [he, ← avg_fixed]
  apply sum_congr rfl
  intro q _
  change _ = Nat.card {e : Edge n // move q.val e = e}
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

theorem avg_moved (p : PermN n) :
    (∑ q : Cyc p, (moved q.val).card) = deficit p * Fintype.card (Cyc p) := by
  let C := Nat.card (Quotient (orbitRel (Cyc p) (Fin n)))
  have hc : C ≤ n := by
    have ht := Nat.card_le_card_of_surjective
      (Quotient.mk (orbitRel (Cyc p) (Fin n))) Quotient.mk_surjective
    simpa [C, Nat.card_eq_fintype_card] using ht
  have hd : deficit p + C = n := by
    have he := congrArg (fun s : Setoid (Fin n) => Nat.card (Quotient s))
      (step_orbit (X := Fin n) p)
    unfold deficit
    change Nat.card (Quotient (Relation.EqvGen.setoid (fun x y => p x = y))) = C at he
    rw [he, Nat.sub_add_cancel hc]
  have hs : (∑ q : Cyc p, (stays q.val).card) = C * Fintype.card (Cyc p) := by
    unfold C
    rw [← avg_fixed]
    apply sum_congr rfl
    intro q _
    change _ = Nat.card {x : Fin n // q.val x = x}
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rfl
  apply Nat.add_right_cancel (m := C * Fintype.card (Cyc p))
  rw [← Nat.add_mul, hd, ← hs, ← sum_add_distrib]
  simp [moving_split, Nat.mul_comm]

theorem support_le (p : PermN n) : (moved p).card ≤ 2 * deficit p := by
  let g : Cyc p := ⟨p, Subgroup.mem_zpowers p⟩
  have h (q : Cyc p) : (moved p).card ≤ (moved q.val).card + (moved (g*q).val).card := by
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro x hx
    simp only [moved, mem_filter, mem_univ, true_and, mem_union] at *
    by_cases t : q.val x = x
    · right
      change p (q.val x) ≠ x
      rwa [t]
    · exact Or.inl t
  have ht := sum_le_sum (s := univ) (fun q _ => h q)
  have he : (∑ x : Cyc p, (moved (g*x).val).card) = ∑ x : Cyc p, (moved x.val).card :=
    Equiv.sum_comp (Equiv.mulLeft g) (fun q : Cyc p => (moved q.val).card)
  rw [sum_add_distrib, he,
      avg_moved, sum_const, card_univ, smul_eq_mul] at ht
  apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := Cyc p))
  nlinarith

theorem moved_sub (p : PermN n) (q : Cyc p) : moved q.val ⊆ moved p := by
  intro x hx
  simp only [moved, mem_filter, mem_univ, true_and] at *
  intro hp
  apply hx
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp q.property
  rw [← hk]
  apply zpow_induction_left (P := fun g : PermN n => g x = x)
  · rfl
  · intro a ha; change p (a x) = x; rwa [ha]
  · intro a ha; change p⁻¹ (a x) = x; rw [ha]; exact p.symm_apply_eq.mpr hp.symm

end
end GraphCounts
