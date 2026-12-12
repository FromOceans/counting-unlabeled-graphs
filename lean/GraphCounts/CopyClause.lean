import GraphCounts.SharedRows

/-! Compile a comparison between disjoint storage and occurrence coordinates
to two relation atoms and one binary link atom per argument. -/
namespace GraphCounts.Tableau.CopyClause
open Decode.Row Finset
variable {S T : Finset ℕ} (e : ↥S ≃ ↥T)

def coords : Bool ⊕ ↥S → Finset ℕ
  | .inl false => S
  | .inl true => T
  | .inr a => {a.val,(e a).val}

theorem sub (i : Bool ⊕ ↥S) : coords e i ⊆ S ∪ T := by
  rcases i with (_|_) | a
  · exact subset_union_left
  · exact subset_union_right
  · intro x hx
    simp only [coords,mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact mem_union_left _ a.property
    · exact mem_union_right _ (e a).property

def allow (v : Bool ⊕ ↥S → Bool) :=
  (∀ a, v (.inr a) = true) → v (.inl false) = v (.inl true)

variable {m k : ℕ} (L : Links m k) (role : ℕ → Role k)
variable (f : (↥S → Fin m) → Bool) (g : (↥T → Fin m) → Bool)

def atom : (i : Bool ⊕ ↥S) → (↥(coords e i) → Fin m) → Bool
  | .inl false, x => f x
  | .inl true, y => g y
  | .inr a, z => decide (L.val (role a.val) (role (e a).val)
      (z ⟨a.val,by simp [coords]⟩) = z ⟨(e a).val,by simp [coords]⟩)

theorem projected_iff (disj : Disjoint S T) :
    (∀ u, allow ((restriction (S ∪ T) (coords e) (sub e)).truth (atom e L role f g) u)) ↔
      copyGuard L role e f g := by
  let left (u : ↥(S ∪ T) → Fin m) (a : ↥S) := u ⟨a.val,mem_union_left _ a.property⟩
  let right (u : ↥(S ∪ T) → Fin m) (a : ↥T) := u ⟨a.val,mem_union_right _ a.property⟩
  simp only [allow,Projection.truth,restriction,atom,decide_eq_true_eq]
  change (∀ u, (∀ a, L.val (role a.val) (role (e a).val) (left u a) = right u (e a)) →
    f (left u) = g (right u)) ↔ _
  constructor
  · intro h x y guard
    let u (a : ↥(S ∪ T)) := if ha : a.val ∈ S then x ⟨a.val,ha⟩
      else y ⟨a.val,(mem_union.mp a.property).resolve_left ha⟩
    have hl : left u = x := by
      funext a
      simp [left,u,a.property]
    have hr : right u = y := by
      funext a
      have ne : a.val ∉ S := fun ha => disjoint_left.mp disj ha a.property
      simp [right,u,ne]
    have hh := h u
    rw [hl,hr] at hh
    exact hh guard
  · intro h u
    exact h _ _

theorem unique_extension (disj : Disjoint S T) :
    copyGuard L role e f g ↔
      ∃! label : (↥(S ∪ T) → Fin m) → {v // allow (S := S) v},
        (restriction (S ∪ T) (coords e) (sub e)).Consistent (atom e L role f g) allow label := by
  rw [← Projection.unique_extension,projected_iff e L role f g disj]

/-- The copied relation and the truth partition together contribute exactly
one extension of each storage table. -/
theorem unique_pair (disj : Disjoint S T) :
    ∃! z : ((↥T → Fin m) → Bool) × ((↥(S ∪ T) → Fin m) → {v // allow (S := S) v}),
      (restriction (S ∪ T) (coords e) (sub e)).Consistent
        (atom e L role f z.1) allow z.2 := by
  obtain ⟨g,hg,ug⟩ := unique_copy L role e f
  obtain ⟨label,hl,ul⟩ := (unique_extension e L role f g disj).mp hg
  refine ⟨(g,label),hl,?_⟩
  rintro ⟨g',label'⟩ h
  have guard : copyGuard L role e f g' := by
    intro x y he
    have all := (projected_iff e L role f g' disj).mp
    apply all _ x y he
    intro u
    rw [← (Projection.consistent_iff _ _ _ label').mp h u]
    exact (label' u).property
  obtain rfl := ug g' guard
  exact Prod.ext rfl (ul label' h)

theorem scores_iff [NeZero m] {K : ℕ} (bound : (S ∪ T).card ≤ K)
    (disj : Disjoint S T) :
    let hm := common_ge m K
    copyGuard L role e f g ↔
      ∃! label : (↥(S ∪ T) → Fin m) → {v // allow (S := S) v}, ∀ v i,
        Decode.G (encoded (labelAt hm) (S ∪ T) (truthCell _ allow label v) (extendRow _))
          (encoded (labelAt hm) (coords e i) (opposite (coords e) (atom e L role f g)
            i (v.val i)) (extendRow _)) /
          floorProduct (fun a => (searchBand (commonRadius m K) m a).1) (coords e i) = 0 := by
  intro hm
  rw [← projected_iff e L role f g disj]
  apply universal_iff_unique_zero
  intro i
  have hc := (card_le_card (sub e i)).trans bound
  apply le_trans _ (denominator_bounds (commonRadius m K)).1.le
  apply le_trans _ (Nat.le_add_left _ _)
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.add_le_add_right hc 1))
    (Nat.add_le_add_right (Nat.mul_le_mul (Nat.pow_le_pow_right (NeZero.pos m) bound)
      (Nat.pow_le_pow_right (NeZero.pos m) hc)) 1)

end GraphCounts.Tableau.CopyClause
