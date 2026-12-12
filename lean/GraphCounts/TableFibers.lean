import GraphCounts.TruthCells

/-! Identify each relation group in an assignment with its typed row fiber. -/
namespace GraphCounts.Decode.Row
open Finset Mark
variable {m K c t : ℕ} [NeZero m]

noncomputable def rowEquiv (m K : ℕ) [NeZero m] (S : Finset ℕ) :
    (↥S → Fin m) ≃ ↥(rowCodes m K S) := by
  let f (x : ↥S → Fin m) : ↥(rowCodes m K S) :=
    ⟨_,mem_rowCodes S (extendRow S x)⟩
  apply Equiv.ofBijective f
  constructor
  · intro x y h
    have eq := (code_eq_iff _ (label_prime (common_ge m K))
      (label_injective (common_ge m K)) S _ _).mp (congrArg Subtype.val h)
    funext a
    simpa [extendRow,a.property] using eq a.val a.property
  · rintro ⟨z,hz⟩
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    exact ⟨x,rfl⟩

namespace Tables
variable (T : Tables c t K) (g : (T.layout m).Assignment) (j : Fin t)

noncomputable def rowFiber (i : Fin (c+(K+K))) :=
  univ.filter fun x : ↥(T.schema j) → Fin m =>
    (g j (rowEquiv m K (T.schema j) x)).val = i

theorem fiber_perm (i : Fin (c+(K+K))) (hi : i ∈ (T.layout m).groups (some j)) :
    (lists ((T.layout m).encode g) i).Perm
      (encoded (labelAt (common_ge m K)) (T.schema j) (T.rowFiber g j i)
        (extendRow (T.schema j))) := by
  classical
  let d := T.layout m
  let e := rowEquiv m K (T.schema j)
  have inj : Function.Injective (fun x => (e x).val) :=
    Subtype.val_injective.comp e.injective
  have hv := (Scheme.encode_valid g).2 j
  apply (List.perm_ext_iff_of_nodup (by rw [lists, ← Multiset.coe_nodup, Multiset.coe_toList]; exact hv.1 i hi)
    ((nodup_toList _).map inj)).mpr
  intro z
  change z ∈ (d.encode g i).toList ↔ z ∈ (T.rowFiber g j i).toList.map (fun x => (e x).val)
  simp only [Multiset.mem_toList,List.mem_map,mem_toList,rowFiber,mem_filter,mem_univ,true_and]
  constructor
  · intro hz
    have hr : z ∈ d.rows j := by
      rw [← hv.2.2]
      exact mem_biUnion.mpr ⟨i,hi,Multiset.mem_toFinset.mpr hz⟩
    let a : ↥(d.rows j) := ⟨z,hr⟩
    refine ⟨e.symm a,?_,?_⟩
    · change (g j (e (e.symm a))).val = i
      rw [e.apply_symm_apply]
      exact (d.mem_encode g j a i hi).mp hz
    · exact congrArg Subtype.val (e.apply_symm_apply a)
  · rintro ⟨x,h,rfl⟩
    exact (d.mem_encode g j (e x) i hi).mpr h

/-- The matrix of any fitting target counts pairs of assigned rows agreeing
on the shared coordinates, after division by the common floor product. -/
theorem matrix_agreement {n : Fin (c+(K+K)) → ℕ} {u : Target (c+(K+K))}
    (fit : (T.layout m).Fits n u g) (l : Fin t) (i h : Fin (c+(K+K)))
    (hi : i ∈ (T.layout m).groups (some j)) (hh : h ∈ (T.layout m).groups (some l)) :
    let S := T.schema j ∩ T.schema l
    u.matrix i h / floorProduct (fun a => (searchBand (commonRadius m K) m a).1) S =
      (((T.rowFiber g j i) ×ˢ (T.rowFiber g l h)).filter fun z =>
        ∀ a ∈ S, extendRow (T.schema j) z.1 a = extendRow (T.schema l) z.2 a).card := by
  dsimp only
  rw [← fit.2.2.2 i h,gcd_perm (T.fiber_perm g j i hi),G_symm,
    gcd_perm (T.fiber_perm g l h hh),G_symm]
  apply narrow_agreement (label_narrow (common_ge m K)) _ _ _ _ _ _
    (label_prime _) (label_injective _)
  have hk (a : Fin t) : (T.schema a).card ≤ K := by simpa using card_le_card (T.bounded a)
  have hc (a b) : (T.rowFiber g a b).card ≤ m^K := by
    apply le_trans (card_le_card (filter_subset _ _))
    simpa using Nat.pow_le_pow_right (NeZero.pos m) (hk a)
  apply le_trans _ (denominator_bounds (commonRadius m K)).1.le
  apply le_trans _ (Nat.le_add_left _ _)
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.add_le_add_right
    ((card_le_card inter_subset_left).trans (hk j)) 1))
    (Nat.add_le_add_right (Nat.mul_le_mul (hc j i) (hc l h)) 1)

end Tables
end GraphCounts.Decode.Row
