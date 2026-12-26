import GraphCounts.PrimeRankSum

/-! At most one crossing part needs to be stored separately.
All parts after it together have weight at most n/(p*(p+1)). -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset
open scoped Classical

theorem crossing {n p : ℕ} (R : Histogram) (h : n < (p+1)*R.sum) :
    ∃ x S T, R = x ::ₘ (S+T) ∧ (p+1)*S.sum ≤ n ∧ n < (p+1)*(x+S.sum) := by
  induction R using Multiset.induction_on with
  | empty => simp at h
  | cons i R ih =>
    by_cases b : (p+1)*R.sum ≤ n
    · rw [Multiset.sum_cons] at h
      exact ⟨i,R,0,by simp,b,h⟩
    obtain ⟨x,S,T,e,u,v⟩ := ih (lt_of_not_ge b)
    exact ⟨x,S,i ::ₘ T,by rw [e,Multiset.add_cons,Multiset.cons_swap],u,v⟩

theorem crossing_cost {n p x s t : ℕ} (h : p*(x+(s+t)) ≤ n)
    (l : n < (p+1)*(x+s)) : p*p*t ≤ n := by
  have a := Nat.mul_le_mul_left (p+1) h
  have b := Nat.mul_le_mul_left p l.le
  nlinarith

def reassemble (a : ℕ × Histogram × Histogram) := putBack (a.1,a.2.1+a.2.2)

theorem rank_bridge (n : ℕ) {p : ℕ} (v : 0 < p) :
    (smoothBags n p p).card ≤
      (n+1)*((smoothBags n p (p+1)).card * (smoothBags n (p+1) (p*p)).card) := by
  let D := range (n+1) ×ˢ smoothBags n p (p+1) ×ˢ smoothBags n (p+1) (p*p)
  have w := Nat.mul_pos v v
  have sub : smoothBags n p p ⊆ D.image reassemble := by
    intro R h
    obtain ⟨b,u⟩ := (smooth_mem v).mp h
    by_cases d : (p+1)*R.sum ≤ n
    · exact mem_image.mpr ⟨(0,R,0),mem_product.mpr ⟨mem_range.mpr (Nat.succ_pos _),
        mem_product.mpr ⟨(smooth_mem (Nat.succ_pos p)).mpr ⟨d,u⟩,
          (smooth_mem w).mpr (by simp)⟩⟩,by simp [reassemble,putBack]⟩
    obtain ⟨x,S,T,rfl,l,a⟩ := crossing R (lt_of_not_ge d)
    rw [Multiset.sum_cons,Multiset.sum_add] at b
    have xp := (u x (by simp)).1
    have lim := (Nat.le_mul_of_pos_left _ v).trans b
    have y : S ∈ smoothBags n p (p+1) :=
      (smooth_mem (Nat.succ_pos p)).mpr ⟨l,fun i hi => u i (by simp [hi])⟩
    have z : T ∈ smoothBags n (p+1) (p*p) := by
      refine (smooth_mem w).mpr ⟨crossing_cost b a,?_⟩
      intro i hi
      have t := u i (by simp [hi])
      exact ⟨t.1,Nat.lt_succ_of_lt t.2⟩
    exact mem_image.mpr ⟨(x,S,T),mem_product.mpr ⟨mem_range.mpr (by dsimp; omega),
      mem_product.mpr ⟨y,z⟩⟩,by simp [reassemble,putBack,xp.ne']⟩
  apply ((card_le_card sub).trans card_image_le).trans
  simp only [D,card_product,card_range,le_refl]

theorem principal_rank (n X : ℕ) :
    principal n ≤ (n+1)*(maxRank n * squareCost n X) := by
  apply Finset.sup_le
  intro p hp
  obtain ⟨_,g,v⟩ := mem_filter.mp hp
  exact (rank_bridge n g.pos).trans (Nat.mul_le_mul_left _
    (Nat.mul_le_mul (lower_rank n g v) (square_bound n X g.pos)))

theorem rank_sandwich (n m X : ℕ) :
    principal n ≤ (n+1)*(maxRank n * squareCost n X) ∧
    maxRank n ≤ sumRank n ∧ sumRank n ≤ (evaluate n m).2.size ∧
    (evaluate n m).2.size ≤ (n+3)*(principal n * errorFactor n X) + (n+1)^2 :=
  ⟨principal_rank n X,max_le_sum n,sum_le_cache n m,(cache_sandwich n m X).2⟩

end GraphCounts.BitLayer.OnePass.Cut
