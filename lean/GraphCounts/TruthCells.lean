import GraphCounts.TableBounds

/-! Compile a universal Boolean constraint on projected atoms to forbidden
pairs of rows. The auxiliary partition has a unique label at each row. -/
namespace GraphCounts.Decode.Row
open Finset Mark

/-- Each union row is compared with every row of each atom table.
The agreement predicate identifies its projection. -/
structure Projection (X I : Type) (Y : I → Type) where
  project : (i : I) → X → Y i
  agrees : (i : I) → X → Y i → Prop
  exact_projection : ∀ i x y, agrees i x y ↔ project i x = y

namespace Projection
variable {X I : Type} {Y : I → Type} (p : Projection X I Y)
variable (atom : (i : I) → Y i → Bool) (allow : (I → Bool) → Prop)

def truth (x : X) (i : I) := atom i (p.project i x)

def Consistent (g : X → {v : I → Bool // allow v}) :=
  ∀ x i y, p.agrees i x y → (g x).val i = atom i y

theorem consistent_iff (g : X → {v : I → Bool // allow v}) :
    p.Consistent atom allow g ↔ ∀ x, (g x).val = p.truth atom x := by
  constructor
  · intro h x
    funext i
    exact h x i _ ((p.exact_projection i x _).mpr rfl)
  · intro h x i y he
    rw [h x,← (p.exact_projection i x y).mp he]
    rfl

theorem unique_extension :
    (∀ x, allow (p.truth atom x)) ↔
      ∃! g : X → {v : I → Bool // allow v}, p.Consistent atom allow g := by
  constructor
  · intro h
    refine ⟨fun x => ⟨_,h x⟩,(p.consistent_iff atom allow _).mpr (fun _ => rfl),?_⟩
    intro f hf
    exact funext fun x => Subtype.ext ((p.consistent_iff atom allow f).mp hf x)
  · rintro ⟨f,hf,_⟩ x
    rw [← (p.consistent_iff atom allow f).mp hf x]
    exact (f x).property

variable [Fintype X] [∀ i, Fintype (Y i)] [∀ i x, DecidablePred (p.agrees i x)]

def conflicts (g : X → {v : I → Bool // allow v}) (v : {v : I → Bool // allow v}) (i : I)
    [DecidableEq (I → Bool)] :=
  ((univ : Finset (X × Y i)).filter fun z =>
    (g z.1).val = v.val ∧ atom i z.2 ≠ v.val i ∧ p.agrees i z.1 z.2).card

theorem zero_iff [DecidableEq (I → Bool)] (g : X → {v : I → Bool // allow v}) :
    (∀ v i, p.conflicts atom allow g v i = 0) ↔ p.Consistent atom allow g := by
  simp only [conflicts,card_eq_zero,eq_empty_iff_forall_notMem,mem_filter,mem_univ,true_and]
  constructor
  · intro h x i y he
    by_contra ne
    exact h (g x) i (x,y) ⟨rfl,Ne.symm ne,he⟩
  · rintro h v i ⟨x,y⟩ ⟨eq,ne,he⟩
    exact ne ((h x i y he).symm.trans (congrFun eq i))

end Projection

/-- The row space of an atom is the set of assignments to its coordinate
subset. Agreement on that subset is precisely equality after restriction. -/
def restriction {I α : Type} (S : Finset ℕ) (A : I → Finset ℕ) (sub : ∀ i, A i ⊆ S) :
    Projection (↥S → α) I (fun i => ↥(A i) → α) where
  project i x a := x ⟨a.val,sub i a.property⟩
  agrees i x y := ∀ a : ↥(A i), x ⟨a.val,sub i a.property⟩ = y a
  exact_projection _ _ _ := ⟨fun h => funext h,fun h => congrFun h⟩

section
variable {I : Type} [Fintype I] {m r : ℕ} [NeZero m] (hm : m ≤ r)
variable (S : Finset ℕ) (A : I → Finset ℕ) (sub : ∀ i, A i ⊆ S)
variable (atom : (i : I) → (↥(A i) → Fin m) → Bool) (allow : (I → Bool) → Prop)
variable (g : (↥S → Fin m) → {v : I → Bool // allow v})

def truthCell (v : {v : I → Bool // allow v}) :=
  (univ : Finset (↥S → Fin m)).filter fun x => (g x).val = v.val

def opposite (i : I) (b : Bool) :=
  (univ : Finset (↥(A i) → Fin m)).filter fun y => atom i y ≠ b

local instance (i : I) (x : ↥S → Fin m) : DecidablePred ((restriction S A sub).agrees i x) :=
  fun y => inferInstanceAs (Decidable (∀ a : ↥(A i), x ⟨a.val, sub i a.property⟩ = y a))
theorem conflict_score (v : {v : I → Bool // allow v}) (i : I)
    (hw : 2*((A i).card+1)*((truthCell S allow g v).card*(opposite A atom i (v.val i)).card+1)
      ≤ denominator r) :
    G (encoded (labelAt hm) S (truthCell S allow g v) (extendRow S))
      (encoded (labelAt hm) (A i) (opposite A atom i (v.val i)) (extendRow (A i))) /
        floorProduct (fun a => (searchBand r m a).1) (A i) =
      (restriction (α := Fin m) S A sub).conflicts atom allow g v i := by
  classical
  have he : S ∩ A i = A i := inter_eq_right.mpr (sub i)
  have h := narrow_agreement (label_narrow hm) S (A i) (truthCell S allow g v)
    (opposite A atom i (v.val i)) (extendRow S) (extendRow (A i))
    (label_prime hm) (label_injective hm) (by rw [he]; exact hw)
  rw [he] at h
  rw [h]
  apply congrArg Finset.card
  ext z
  simp only [mem_filter,mem_product,truthCell,opposite,mem_univ,true_and,
    restriction]
  constructor
  · rintro ⟨⟨ha,hb⟩,hc⟩
    exact ⟨ha,hb,fun a => by simpa [extendRow,a.property,sub i a.property] using hc a.val a.property⟩
  · rintro ⟨ha,hb,hc⟩
    exact ⟨⟨ha,hb⟩,fun a h => by simpa [extendRow,h,sub i h] using hc ⟨a,h⟩⟩

/-- For a realized target containing the truth cells and opposite atom
cells, the indicated matrix entries test consistency of the whole labeling. -/
theorem matrix_zero_iff_consistent {k : ℕ} {n : Fin k → ℕ} {u : Target k}
    {R : Fin k → Mark.Shape} (hR : R ∈ u.families n)
    (a : {v : I → Bool // allow v} → Fin k) (b : I → Bool → Fin k)
    (ha : ∀ v, (lists R (a v)).Perm
      (encoded (labelAt hm) S (truthCell S allow g v) (extendRow S)))
    (hb : ∀ i bit, (lists R (b i bit)).Perm
      (encoded (labelAt hm) (A i) (opposite A atom i bit) (extendRow (A i))))
    (width : ∀ v i, 2*((A i).card+1)*
      ((truthCell S allow g v).card*(opposite A atom i (v.val i)).card+1) ≤ denominator r) :
    (∀ v i, u.matrix (a v) (b i (v.val i)) /
      floorProduct (fun j => (searchBand r m j).1) (A i) = 0) ↔
      (restriction S A sub).Consistent atom allow g := by
  classical
  rw [← (restriction S A sub).zero_iff atom allow g]
  apply forall_congr'
  intro v
  apply forall_congr'
  intro i
  rw [← conflict_score hm S A sub atom allow g v i (width v i)]
  have hu := ((u.family_iff R).mp hR).2
  rw [gcd_perm (ha v).symm,G_symm,gcd_perm (hb i (v.val i)).symm,G_symm,hu.2.2]

omit g in
theorem universal_iff_unique_zero
    (width : ∀ i, 2*((A i).card+1)*(m^S.card*m^(A i).card+1) ≤ denominator r) :
    (∀ x, allow ((restriction S A sub).truth atom x)) ↔
      ∃! g : (↥S → Fin m) → {v : I → Bool // allow v}, ∀ v i,
        G (encoded (labelAt hm) S (truthCell S allow g v) (extendRow S))
          (encoded (labelAt hm) (A i) (opposite A atom i (v.val i)) (extendRow (A i))) /
          floorProduct (fun a => (searchBand r m a).1) (A i) = 0 := by
  rw [(restriction S A sub).unique_extension atom allow]
  apply existsUnique_congr
  intro g
  rw [← (restriction S A sub).zero_iff atom allow g]
  apply forall_congr'
  intro v
  apply forall_congr'
  intro i
  rw [conflict_score hm S A sub atom allow g v i]
  have hl : (truthCell S allow g v).card ≤ m^S.card := by
    simpa using card_le_card (filter_subset _ (univ : Finset (↥S → Fin m)))
  have hr : (opposite A atom i (v.val i)).card ≤ m^(A i).card := by
    simpa using card_le_card (filter_subset _ (univ : Finset (↥(A i) → Fin m)))
  exact (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul hl hr) 1)).trans (width i)

end
end GraphCounts.Decode.Row
