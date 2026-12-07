import GraphCounts.Unweight

/-! Extract unweighted counts of actual permutations by edge-orbit number. -/
namespace GraphCounts.Mark
noncomputable section
open Finset Decode

def selected (n : ℕ) (s : Finset Shape) :=
  (univ : Finset (PermN n)).filter (fun p => (shape p).parts ∈ s)

theorem class_digit {n c : ℕ} {R : Shape} (hr : R ∈ types n c) (b : ℕ) :
    (∑ p ∈ (univ : Finset (PermN n)).filter (fun p => (shape p).parts = R), b^E p) =
      number R * b^energy R.toList := by
  obtain ⟨hp,hs,_⟩ := mem_types.mp hr
  let P : Nat.Partition n := ⟨R,fun {_} hx => hp _ hx,hs⟩
  have hc : number R = (classOf P).card := by
    unfold number
    rw [hs]
    exact Nat.div_eq_of_eq_mul_left (z_pos hp) (class_formula P).symm
  rw [hc,← smul_eq_mul,← sum_const]
  have he : (univ : Finset (PermN n)).filter (fun p => (shape p).parts = R) = classOf P := by
    ext p
    simp only [classOf,mem_filter,Nat.Partition.ext_iff]
    rfl
  rw [he]
  apply sum_congr rfl
  intro p hp
  have hh : (shape p).parts = R := congrArg Nat.Partition.parts (mem_filter.mp hp).2
  rw [energy_eq_orbits (p := p) (L := R.toList) (by rw [Multiset.coe_toList,← hh]; rfl)]

theorem selected_sum {n c : ℕ} {s : Finset Shape} (hs : s ⊆ types n c) (b : ℕ) :
    (∑ p ∈ selected n s, b^E p) = ∑ R ∈ s, number R * b^energy R.toList := by
  have hm (p) (hp : p ∈ selected n s) : (shape p).parts ∈ s := (mem_filter.mp hp).2
  rw [← sum_fiberwise_of_maps_to (g := fun p => (shape p).parts) hm]
  apply sum_congr rfl
  intro R hr
  rw [← class_digit (hs hr)]
  apply sum_congr _ (fun _ _ => rfl)
  ext p
  simp only [selected,mem_filter,mem_univ,true_and]
  exact ⟨fun h => h.2,fun h => ⟨by rw [h]; exact hr,h⟩⟩

theorem orbit_histogram {n c t o : ℕ} (ht : t%2 = 1) (hb : n.factorial < 2^t)
    (s : Finset Shape) (hs : ∀ R ∈ s, R ∈ types n c ∧ oddCount R.toList = o)
    (i : ℕ) :
    (((∑ M ∈ s.image (stretch t), wt M) * (n.factorial * t^c) /
      ((t*n).factorial * 2^((t/2)*o))) / (2^t)^i) % (2^t) =
      ((selected n s).filter (fun p => E p = i)).card := by
  rw [sum_image (stretch_inj (t := t) (by omega)).injOn,unweight_sum ht s hs,
    ← selected_sum (n := n) (c := c) (s := s) (fun R h => (hs R h).1)]
  have hcard := (selected n s).card_le_univ
  rw [Fintype.card_perm,Fintype.card_fin] at hcard
  exact histogram _ E (n.choose 2+i+1) _ (fun p _ => by have := orbit_bound p; omega)
    (hcard.trans_lt hb) i (by omega)

/-- The numerator can be supplied by the weighted count on tn vertices.
The predicate transport equivalence is required only on dilated types. -/
theorem refined_histogram {n c t o : ℕ} (ht : t%2 = 1) (hb : n.factorial < 2^t)
    (s : Finset Shape) (hs : ∀ R ∈ s, R ∈ types n c ∧ oddCount R.toList = o)
    (P : Shape → Prop) [DecidablePred P]
    (transport : ∀ R ∈ types n c, P (stretch t R) ↔ R ∈ s) (i : ℕ) :
    ((refined (t*n) c (fun M => F t M.toList = t*c ∧ P M) *
      (n.factorial * t^c) / ((t*n).factorial * 2^((t/2)*o))) / (2^t)^i) % (2^t) =
      ((selected n s).filter (fun p => E p = i)).card := by
  rw [refined_types,← filter_filter,← stretch_image (t := t) (by omega)]
  have he : ((types n c).image (stretch t)).filter P = s.image (stretch t) := by
    ext M
    constructor
    · intro h
      obtain ⟨hm,hp⟩ := mem_filter.mp h
      obtain ⟨R,hr,rfl⟩ := mem_image.mp hm
      exact mem_image.mpr ⟨R,(transport R hr).mp hp,rfl⟩
    · intro h
      obtain ⟨R,hr,rfl⟩ := mem_image.mp h
      have hR := (hs R hr).1
      exact mem_filter.mpr ⟨mem_image.mpr ⟨R,hR,rfl⟩,(transport R hR).mpr hr⟩
  rw [he]
  exact orbit_histogram ht hb s hs i

end
end GraphCounts.Mark
