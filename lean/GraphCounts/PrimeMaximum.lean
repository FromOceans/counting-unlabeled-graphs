import GraphCounts.PrimeUpper

/-! For cache keys, only the largest test length must fit.
Removing a single part suffices to make every remaining part visible. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset
open scoped Classical

noncomputable def visibles (n p : ℕ) := (smoothBags n p p).filter (Visible n p)

theorem visible_count (n m : ℕ) {p : ℕ} (g : Nat.Prime p) (v : 5 ≤ p) :
    (visibles n p).card ≤ (evaluate n m).2.size := by
  obtain ⟨P,J,e,u,l,a⟩ := threshold n g v
  rw [← Std.HashMap.length_keys,← List.toFinset_card_of_nodup Std.HashMap.nodup_keys]
  apply card_le_card_of_injOn (fun R => (J,state n J (witness p R)))
  · intro R h
    obtain ⟨b,z⟩ := (smooth_mem g.pos).mp (mem_filter.mp h).1
    apply List.mem_toFinset.mpr
    apply Std.HashMap.mem_keys.mpr
    apply (cache_iff _ _ _).mpr
    refine ⟨u,P,witness p R,e,by rwa [witness_sum],?_,rfl⟩
    intro i hi
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
    have t := Multiset.mem_toList.mp hx
    exact l x (z _ t).1 ((Nat.mul_le_mul_left p (Multiset.le_sum_of_mem t)).trans b)
  · intro R h T k z
    exact visible_inj g a (mem_filter.mp h).2 (mem_filter.mp k).2 (congrArg Prod.snd z)

def putBack (z : ℕ × Histogram) : Histogram :=
  if z.1 = 0 then z.2 else z.1 ::ₘ z.2

theorem remove_max (n : ℕ) {p : ℕ} (v : 0 < p) :
    (smoothBags n p p).card ≤ (n+1)*(visibles n p).card := by
  let S := range (n+1) ×ˢ visibles n p
  have sub : smoothBags n p p ⊆ S.image putBack := by
    intro R h
    by_cases t : R = 0
    · subst R
      exact mem_image.mpr ⟨(0,0),mem_product.mpr ⟨mem_range.mpr (by omega),
        mem_filter.mpr ⟨h,by simp [Visible]⟩⟩,by simp [putBack]⟩
    obtain ⟨x,hx⟩ := Multiset.exists_mem_of_ne_zero t
    obtain ⟨y,hy,top⟩ := exists_max_image R.toFinset id ⟨x,Multiset.mem_toFinset.mpr hx⟩
    have r := Multiset.mem_toFinset.mp hy
    obtain ⟨b,z⟩ := (smooth_mem v).mp h
    have a := (z y r).1
    have d := (Multiset.le_sum_of_mem r).trans ((Nat.le_mul_of_pos_left _ v).trans b)
    have s := congrArg Multiset.sum (Multiset.cons_erase r)
    rw [Multiset.sum_cons] at s
    rw [← s,mul_add] at b
    have w := Nat.le_mul_of_pos_left y v
    have rest : ∀ i ∈ R.erase y, i ∈ R := fun _ => Multiset.mem_of_le (Multiset.erase_le _ _)
    refine mem_image.mpr ⟨(y,R.erase y),mem_product.mpr ⟨mem_range.mpr (by omega),
      mem_filter.mpr ⟨(smooth_mem v).mpr ⟨by dsimp; omega,fun i hi => z i (rest i hi)⟩,?_⟩⟩,?_⟩
    · intro i hi
      have l : i ≤ y := top i (Multiset.mem_toFinset.mpr (rest _ hi))
      exact ⟨(z i (rest _ hi)).1,(z i (rest _ hi)).2,by dsimp; omega⟩
    · simpa [putBack,a.ne'] using Multiset.cons_erase r
  apply (card_le_card sub).trans
  apply card_image_le.trans
  unfold S
  rw [card_product,card_range]

theorem smooth_lower (n m : ℕ) {p : ℕ} (g : Nat.Prime p) (v : 5 ≤ p) :
    (smoothBags n p p).card ≤ (n+1)*(evaluate n m).2.size :=
  (remove_max n g.pos).trans (Nat.mul_le_mul_left _ (visible_count n m g v))

end GraphCounts.BitLayer.OnePass.Cut
