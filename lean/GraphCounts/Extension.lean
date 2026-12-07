import GraphCounts.Unconditional

/-! Extending a permutation by fixed points preserves its normalized weight. -/
namespace GraphCounts
noncomputable section
open Finset Equiv
variable {s n : ℕ}

def fixedSets (p : PermN n) :=
  (univ.powersetCard 2).filter (fun t => t.map p.toEmbedding = t)

def swaps (p : PermN n) := fixedSets p \ (stays p).powersetCard 2

theorem stable_split (p : PermN n) :
    (stable p).card = (swaps p).card + (stays p).card.choose 2 := by
  have h : (stays p).powersetCard 2 ⊆ fixedSets p := by
    intro t ht
    obtain ⟨h,hc⟩ := mem_powersetCard.mp ht
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hc⟩,?_⟩
    have hf (x) (hx : x ∈ t) : p x = x := (mem_filter.mp (h hx)).2
    ext y
    rw [mem_map]
    constructor
    · rintro ⟨x,hx,rfl⟩
      change p x ∈ t
      rwa [hf x hx]
    · intro hy
      exact ⟨y,hy,hf y hy⟩
  rw [← card_powersetCard, swaps, card_sdiff_add_card_eq_card h]
  apply card_bij (fun e _ => e.val)
  · intro e he
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,e.property⟩,
      congrArg Subtype.val (mem_filter.mp he).2⟩
  · exact fun _ _ _ _ => Subtype.ext
  · intro t ht
    obtain ⟨hm,hf⟩ := mem_filter.mp ht
    exact ⟨⟨t,(mem_powersetCard.mp hm).2⟩,mem_filter.mpr ⟨mem_univ _,Subtype.ext hf⟩,rfl⟩

theorem swap_iff (p : PermN n) (t : Finset (Fin n)) :
    t ∈ swaps p ↔ ∃ x, p x ≠ x ∧ p (p x) = x ∧ t = {x,p x} := by
  constructor
  · intro ht
    obtain ⟨ha,hb⟩ := mem_sdiff.mp ht
    obtain ⟨hc,hf⟩ := mem_filter.mp ha
    have h2 := (mem_powersetCard.mp hc).2
    obtain ⟨x,hx,hn⟩ := Finset.not_subset.mp
      (show ¬ t ⊆ stays p from fun h => hb (mem_powersetCard.mpr ⟨h,h2⟩))
    have hne : p x ≠ x := by simpa [stays] using hn
    have hm (y) (hy : y ∈ t) : p y ∈ t := by
      rw [← hf]
      exact mem_map.mpr ⟨y,hy,rfl⟩
    have he : t = {x,p x} := by
      symm
      apply eq_of_subset_of_card_le (insert_subset hx (singleton_subset_iff.mpr (hm x hx)))
      simp [h2,hne.symm]
    have hu := hm _ (hm x hx)
    rw [he,mem_insert,mem_singleton] at hu
    exact ⟨x,hne,hu.resolve_right (fun h => hne (p.injective h)),he⟩
  · rintro ⟨x,hx,hh,rfl⟩
    apply mem_sdiff.mpr
    constructor
    · refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,by simp [hx.symm]⟩,?_⟩
      simp [hh, pair_comm]
    · intro ht
      exact hx (mem_filter.mp ((mem_powersetCard.mp ht).1 (mem_insert_self _ _))).2

variable {S : Finset (Fin n)} (e : Fin s ≃ ↥S)
def inc : Fin s ↪ Fin n := e.toEmbedding.trans (Function.Embedding.subtype _)
def extPerm : PermN s →* PermN n := Perm.extendDomainHom e

@[simp] theorem ext_inc (p : PermN s) (x : Fin s) :
    extPerm e p (inc e x) = inc e (p x) := Perm.extendDomain_apply_image p e x

theorem ext_out (p : PermN s) (x : Fin n) (hx : x ∉ S) :
    extPerm e p x = x := Perm.extendDomain_apply_not_subtype p e hx

theorem ext_inj : Function.Injective (extPerm e) := by
  intro p q he
  apply Equiv.ext; intro x
  apply (inc e).injective
  rw [← ext_inc, ← ext_inc, he]

theorem in_inc {x : Fin n} (hx : x ∈ S) : ∃ y, inc e y = x := by
  obtain ⟨y, hy⟩ := e.surjective ⟨x,hx⟩
  exact ⟨y,congrArg Subtype.val hy⟩

theorem moved_ext (p : PermN s) : moved (extPerm e p) = (moved p).map (inc e) := by
  ext x
  by_cases hx : x ∈ S
  · obtain ⟨y,rfl⟩ := in_inc e hx
    simp [moved]
  · have h : ∀ y, inc e y ≠ x := fun y he => hx (he ▸ (show inc e y ∈ S from (e y).property))
    simp [moved,ext_out e p x hx,mem_map,h]

theorem swaps_ext (p : PermN s) : (swaps (extPerm e p)).card = (swaps p).card := by
  symm
  apply card_bij (fun t _ => t.map (inc e))
  · intro t ht
    obtain ⟨x,hx,hh,rfl⟩ := (swap_iff p t).mp ht
    exact (swap_iff _ _).mpr ⟨inc e x, by simp [hx], by simp [hh], by simp⟩
  · exact fun _ _ _ _ h => map_injective (inc e) h
  · intro t ht
    obtain ⟨x,hx,hh,rfl⟩ := (swap_iff _ _).mp ht
    obtain ⟨y,rfl⟩ := in_inc e (show x ∈ S by by_contra h; exact hx (ext_out e p x h))
    simp at hx hh
    exact ⟨{y,p y}, (swap_iff _ _).mpr ⟨y,hx,hh,rfl⟩,by simp⟩

theorem stable_ext (p : PermN s) :
    (stable (extPerm e p)).card + s.choose 2 + n*(moved p).card =
      (stable p).card + n.choose 2 + s*(moved p).card := by
  rw [stable_split, stable_split, swaps_ext]
  have ha := moving_split (extPerm e p)
  rw [moved_ext,card_map] at ha
  have hb := moving_split p
  have hc := two_choose (stays (extPerm e p)).card
  have hd := two_choose (stays p).card
  have he := two_choose n
  have hf := two_choose s
  have aux (a b c : ℕ) (h : a+b=c) : b*b + 2*c*a = c*c + a*a := by
    subst c; ring
  nlinarith only [ha,hb,hc,hd,he,hf,aux _ _ _ ha,aux _ _ _ hb]

def extendCyc (p : PermN s) : Cyc p ≃ Cyc (extPerm e p) := by
  let f : Cyc p → Cyc (extPerm e p) := fun q => ⟨extPerm e q.val, by
    obtain ⟨k,hk⟩ := Subgroup.mem_zpowers_iff.mp q.property
    exact Subgroup.mem_zpowers_iff.mpr ⟨k,by rw [← hk,map_zpow]⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro q r h
    exact Subtype.ext (ext_inj e (congrArg Subtype.val h))
  · intro q
    obtain ⟨k,hk⟩ := Subgroup.mem_zpowers_iff.mp q.property
    refine ⟨⟨p^k,Subgroup.mem_zpowers_iff.mpr ⟨k,rfl⟩⟩,Subtype.ext ?_⟩
    change extPerm e (p^k) = q.val
    rwa [map_zpow]

theorem deficit_ext (p : PermN s) : deficit (extPerm e p) = deficit p := by
  apply Nat.eq_of_mul_eq_mul_right (Fintype.card_pos (α := Cyc p))
  rw [← avg_moved p, Fintype.card_congr (extendCyc e p), ← avg_moved,
    ← Equiv.sum_comp (extendCyc e p) (fun q => (moved q.val).card)]
  apply sum_congr rfl
  intro q _
  change (moved (extPerm e q.val)).card = _
  rw [moved_ext,card_map]

theorem energy_ext (p : PermN s) :
    E (extPerm e p) + s.choose 2 + n*deficit p = E p + n.choose 2 + s*deficit p := by
  have hh := sum_congr (s₁ := (univ : Finset (Cyc p))) rfl
    (fun q _ => stable_ext e q.val)
  have he : (∑ q : Cyc p, (stable (extPerm e q.val)).card) =
      E (extPerm e p) * Fintype.card (Cyc p) := by
    rw [Fintype.card_congr (extendCyc e p), ← avg_edges,
      ← Equiv.sum_comp (extendCyc e p) (fun q => (stable q.val).card)]
    rfl
  simp only [sum_add_distrib, ← mul_sum, avg_edges, avg_moved, he, sum_const, card_univ,
    smul_eq_mul] at hh
  apply Nat.eq_of_mul_eq_mul_right (Fintype.card_pos (α := Cyc p))
  nlinarith only [hh]

/-- This exponent also works at small n, when the binary cut would be negative. -/
def normWeight (p : PermN n) := 2^(E p + n*deficit p - n.choose 2)

theorem norm_ext (p : PermN s) : normWeight (extPerm e p) = normWeight p := by
  unfold normWeight
  rw [deficit_ext]
  have := energy_ext e p
  congr 1
  omega

end
end GraphCounts
