import GraphCounts.Extension

/-! The binomial expansion by exact support, including n below the sample interval. -/
namespace GraphCounts
noncomputable section
open Finset Equiv
variable {s n : ℕ} {S : Finset (Fin n)} (e : Fin s ≃ ↥S)

theorem inc_univ : univ.map (inc e) = S := by
  ext x
  rw [mem_map]
  constructor
  · rintro ⟨y,_,rfl⟩
    exact (e y).property
  · intro hx
    obtain ⟨y,hy⟩ := in_inc e hx
    exact ⟨y,mem_univ _,hy⟩

theorem restrict_exists (p : PermN n) (hp : moved p = S) :
    ∃ q : PermN s, extPerm e q = p := by
  have h (x : Fin n) : p x ∈ S ↔ x ∈ S := by
    rw [← hp]
    simp [moved]
  let q := e.permCongr.symm (p.subtypePerm h)
  refine ⟨q, Equiv.ext fun x => ?_⟩
  by_cases hx : x ∈ S
  · obtain ⟨y,rfl⟩ := in_inc e hx
    rw [ext_inc]
    change (e (q y)).val = p (e y).val
    rw [show q = _ from rfl, permCongr_symm_apply, apply_symm_apply]
    rfl
  · rw [ext_out e q x hx]
    rw [← hp] at hx
    simp [moved] at hx
    exact hx.symm

def coeff (d s : ℕ) :=
  ∑ p ∈ (stratum s d).filter (fun p => moved p = univ), normWeight p

def normalized (n d : ℕ) := ∑ p ∈ stratum n d, normWeight p

theorem fiber_eq (d : ℕ) (hs : S.card = s) :
    (∑ p ∈ (stratum n d).filter (fun p => moved p = S), normWeight p) = coeff d s := by
  let f := enumSet S s hs
  symm
  unfold coeff
  apply sum_bij (fun p _ => extPerm f p)
  · intro p hp
    obtain ⟨hm,he⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · rw [deficit_ext]; exact (mem_filter.mp hm).2
    · rw [moved_ext,he,inc_univ]
  · exact fun _ _ _ _ h => ext_inj f h
  · intro p hp
    obtain ⟨hm,he⟩ := mem_filter.mp hp
    obtain ⟨q,rfl⟩ := restrict_exists f p he
    refine ⟨q,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩,rfl⟩
    · rw [← deficit_ext f]; exact (mem_filter.mp hm).2
    · apply map_injective (inc f)
      rw [← moved_ext, he, inc_univ]
  · exact fun p _ => (norm_ext f p).symm

def binEval (c : ℕ → ℕ) (D n : ℕ) := ∑ i ∈ range (D+1), n.choose i * c i

theorem expansion (n d : ℕ) : normalized n d = binEval (coeff d) (2*d) n := by
  have h (p : PermN n) (hp : p ∈ stratum n d) : (moved p).card ∈ range (2*d+1) := by
    have h := support_le p
    rw [(mem_filter.mp hp).2] at h
    exact mem_range.mpr (by omega)
  unfold normalized binEval
  rw [← sum_fiberwise_of_maps_to (g := fun p => (moved p).card) h normWeight]
  apply sum_congr rfl
  intro s _
  have hs (p : PermN n) (hp : p ∈ (stratum n d).filter (fun p => (moved p).card = s)) :
      moved p ∈ univ.powersetCard s :=
    mem_powersetCard.mpr ⟨subset_univ _,(mem_filter.mp hp).2⟩
  rw [← sum_fiberwise_of_maps_to (g := moved) hs normWeight]
  calc
    _ = ∑ _S ∈ (univ : Finset (Fin n)).powersetCard s, coeff d s := by
      apply sum_congr rfl
      intro T hT
      have ht := (mem_powersetCard.mp hT).2
      rw [← fiber_eq d ht]
      apply sum_congr _ (fun _ _ => rfl)
      ext p
      simp only [mem_filter]
      constructor
      · exact fun hp => ⟨hp.1.1,hp.2⟩
      · exact fun hp => ⟨⟨hp.1,by rw [hp.2,ht]⟩,hp.2⟩
    _ = _ := by rw [sum_const,card_powersetCard,card_univ,Fintype.card_fin,smul_eq_mul]

end
end GraphCounts
