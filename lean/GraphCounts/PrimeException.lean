import GraphCounts.PrimeSquare

/-! Separate parts containing the boundary prime. Removing it charges
their residuals at the square of the prime. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset

variable {x p r n : ℕ}

theorem leading_factor (h : 0 < x) :
    (word x).headD 0 = 0 ∨
      Nat.Prime ((word x).headD 0) ∧ (word x).headD 0 ∣ x := by
  have a := word_valid x
  have b := word_prod h
  generalize word x = w at a b ⊢
  cases w with
  | nil => exact .inl rfl
  | cons y w => exact .inr ⟨head_prime a,by rw [← b]; exact dvd_mul_right _ _⟩

theorem leading_mono (a : 0 < x) (b : 0 < r) (c : r ∣ x) :
    (word r).headD 0 ≤ (word x).headD 0 := by
  rcases leading_factor b with z|⟨u,v⟩
  · rw [z]; exact Nat.zero_le _
  · by_contra! e
    exact below_head (word_valid x) e u (by rw [word_prod a]; exact v.trans c)

theorem split_bags (n : ℕ) (v : 0 < p) :
    (smoothBags n (p+1) p).card ≤
      (smoothBags n p p).card * (smoothBags n (p+1) (p*p)).card := by
  let A := smoothBags n p p ×ˢ smoothBags n (p+1) (p*p)
  let f := fun z : Histogram × Histogram => z.1 + z.2.map (p * ·)
  have s : smoothBags n (p+1) p ⊆ A.image f := by
    intro R h
    obtain ⟨b,a⟩ := (smooth_mem v).mp h
    let D := R.filter fun i => p ∣ i
    let S := R.filter fun i => ¬p ∣ i
    let T := D.map (· / p)
    have l : D + S = R := Multiset.filter_add_not _ R
    have t : T.map (p * ·) = D := by
      rw [show T = D.map (· / p) from rfl,Multiset.map_map]
      exact (Multiset.map_congr (g := id) rfl
        (fun _ hi => Nat.mul_div_cancel' (Multiset.mem_filter.mp hi).2)).trans (Multiset.map_id D)
    have d : D.sum = p*T.sum := by
      rw [← t]
      simpa using (Multiset.sum_map_mul_left (a := p) (s := T) (f := id))
    have e := congrArg Multiset.sum l
    rw [Multiset.sum_add,d] at e
    rw [← e,mul_add,← mul_assoc] at b
    have hs : S ∈ smoothBags n p p := by
      refine (smooth_mem v).mpr ⟨by omega,?_⟩
      intro i hi
      obtain ⟨u,z⟩ := Multiset.mem_filter.mp hi
      obtain ⟨y,k⟩ := a i u
      refine ⟨y,?_⟩
      rcases leading_factor y with r|⟨_,r⟩
      · omega
      · by_contra! w
        exact z (by rwa [show p = (word i).headD 0 by omega])
    have ht : T ∈ smoothBags n (p+1) (p*p) := by
      refine (smooth_mem (Nat.mul_pos v v)).mpr ⟨by omega,?_⟩
      intro i hi
      obtain ⟨j,hj,rfl⟩ := Multiset.mem_map.mp hi
      obtain ⟨u,z⟩ := Multiset.mem_filter.mp hj
      obtain ⟨y,k⟩ := a j u
      have c := Nat.div_pos (Nat.le_of_dvd y z) v
      exact ⟨c,(leading_mono y c (Nat.div_dvd_of_dvd z)).trans_lt k⟩
    exact mem_image.mpr ⟨(S,T),mem_product.mpr ⟨hs,ht⟩,by simp only [f,t,add_comm S,l]⟩
  exact (card_le_card s).trans (card_image_le.trans_eq (card_product _ _))

theorem below_prime (n : ℕ) (v : 5 ≤ p) :
    ∃ r, Nat.Prime r ∧ 5 ≤ r ∧ r ≤ p ∧
      smoothBags n (p+1) p ⊆ smoothBags n (r+1) r := by
  have a : 5 ∈ smallPrimes p := mem_filter.mpr ⟨mem_range.mpr (by omega),by decide⟩
  obtain ⟨r,hr,top⟩ := exists_max_image (smallPrimes p) id ⟨5,a⟩
  obtain ⟨l,g⟩ := mem_filter.mp hr
  have d := Nat.le_of_lt_succ (mem_range.mp l)
  refine ⟨r,g,top _ a,d,?_⟩
  intro R h
  obtain ⟨b,t⟩ := (smooth_mem (show 0 < p by omega)).mp h
  refine (smooth_mem g.pos).mpr ⟨(Nat.mul_le_mul_right _ d).trans b,?_⟩
  intro i hi
  obtain ⟨u,z⟩ := t i hi
  refine ⟨u,Nat.lt_succ_of_le ?_⟩
  rcases leading_factor u with e|⟨e,_⟩
  · rw [e]; exact Nat.zero_le _
  · exact top _ (mem_filter.mpr ⟨mem_range.mpr z,e⟩)

end GraphCounts.BitLayer.OnePass.Cut
