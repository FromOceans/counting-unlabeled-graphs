import GraphCounts.PrimeCodePack

/-! On a positive alphabet, the parities of the counts of multiples
form a triangular change of coordinates on the Boolean cube. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section

open Extremal

def paritySet (T : Finset ℕ) (R : Histogram) :=
  T.filter fun i => mult i R.toList % 2 = 1

theorem mult_subset {T X : Finset ℕ} (u : X ⊆ T) (i : ℕ) :
    mult i X.val.toList = ∑ j ∈ T, if j ∈ X then mark i j else 0 := by
  rw [← sum_filter,show T.filter (· ∈ X) = X by ext j; simp only [mem_filter]; exact and_iff_right_of_imp (@u j)]
  unfold mult
  rw [← Multiset.sum_coe,← Multiset.map_coe,Multiset.coe_toList]
  rfl

theorem parity_inj {T : Finset ℕ} (pos : ∀ i ∈ T, 0 < i) :
    Set.InjOn (paritySet T) ↑(T.powerset.image Finset.val) := by
  intro R hR U hU e
  obtain ⟨X,x,rfl⟩ := mem_image.mp hR
  obtain ⟨Y,y,rfl⟩ := mem_image.mp hU
  have s := mem_powerset.mp x
  have t := mem_powerset.mp y
  by_contra ne
  let D := symmDiff X Y
  have a : D.Nonempty := by
    by_contra v
    exact ne (congrArg Finset.val (symmDiff_eq_bot.mp (not_nonempty_iff_eq_empty.mp v)))
  obtain ⟨i,hi,top⟩ := exists_max_image D id a
  have u : i ∈ T := union_subset s t (symmDiff_subset_union hi)
  have b := (show i ∈ paritySet T X.val ↔ i ∈ paritySet T Y.val by rw [e])
  simp only [paritySet,mem_filter,u,true_and,mult_subset s,mult_subset t] at b
  have g : (∑ j ∈ T.erase i, if j ∈ X then mark i j else 0) =
      ∑ j ∈ T.erase i, if j ∈ Y then mark i j else 0 := by
    apply sum_congr rfl
    intro j hj
    obtain ⟨d,l⟩ := mem_erase.mp hj
    by_cases dv : i ∣ j
    · have f : j ∉ D := fun r => d (le_antisymm (top _ r) (Nat.le_of_dvd (pos _ l) dv))
      have p : j ∈ X ↔ j ∈ Y := by
        simp only [D,mem_symmDiff] at f
        tauto
      simp only [p]
    · simp [mark,dv]
  rw [← add_sum_erase _ _ u,← add_sum_erase _ (fun j => if j ∈ Y then mark i j else 0) u,g] at b
  rcases mem_symmDiff.mp hi with ⟨p,q⟩|⟨p,q⟩ <;> simp only [p,q,if_true,if_false,mark,
    dvd_refl,zero_add] at b <;> omega

theorem parity_pack {T : Finset ℕ} {r : ℕ} (pos : ∀ i ∈ T, 0 < i) (h : 5*r ≤ T.card) :
    ∃ S ⊆ T.powerset.image Finset.val, S.card = 2^r ∧
      ∀ R ∈ S, ∀ U ∈ S, R ≠ U → r < (symmDiff (paritySet T R) (paritySet T U)).card := by
  let V := T.powerset.image Finset.val
  have full : V.image (paritySet T) = T.powerset := by
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr (fun _ _ => mem_powerset.mpr (filter_subset _ _))
    · rw [card_image_of_injOn (parity_inj pos),card_powerset,subset_count]
  obtain ⟨C,s,a,b⟩ := pack_code h
  let S := V.filter fun R => paritySet T R ∈ C
  have inc : S ⊆ V := filter_subset _ _
  have eq : S.image (paritySet T) = C := by
    apply Subset.antisymm (image_subset_iff.mpr (fun _ h => (mem_filter.mp h).2))
    intro X hx
    obtain ⟨R,hR,rfl⟩ := mem_image.mp (full.symm ▸ s hx : X ∈ V.image (paritySet T))
    exact mem_image.mpr ⟨R,mem_filter.mpr ⟨hR,hx⟩,rfl⟩
  refine ⟨S,inc,?_,?_⟩
  · rw [← card_image_of_injOn ((parity_inj pos).mono (show ↑S ⊆ (V : Set Histogram) from inc)),eq,b]
  · intro R u U v ne
    exact a _ (mem_filter.mp u).2 _ (mem_filter.mp v).2
      (fun e => ne (parity_inj pos (inc u) (inc v) e))

end
end GraphCounts.BitLayer.OnePass.Cut
