import GraphCounts.PrimeSignedMask

/-! An even versus odd rectangle can be translated by twos and ones.
A sum of products with prescribed support must pay for every block. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


variable {n e s u v r q B d : ℕ} {f : Fin s → ℕ → ℕ → ℚ} {T : Finset ℕ}

theorem products_cut {P J : List ℕ} (a : MaskedProducts n e f) (h : P.Disjoint J) :
    SmallCut e n P J s := by
  let row := fun i : ↥(available n P) => i.val.toList
  let col := fun i : ↥(available n J) => i.val.toList
  have ok {I : List ℕ} (i : ↥(available n I)) (k) (w : k ∈ i.val.toList) :
      k ∈ I ∧ 0 < k ∧ k ≤ n := by
    obtain ⟨b,c⟩ := available_iff.mp i.property
    have y := Multiset.mem_toList.mp w
    exact ⟨(c k y).2,(c k y).1,(Multiset.le_sum_of_mem y).trans b⟩
  refine ⟨productMinor f n row col,product_minor_rank _ _ _ _ _ _ h
    (fun i k w => (ok i k w).1) (fun j k w => (ok j k w).1),?_⟩
  intro i j
  have p : OnMenu n (row i ++ col j) := fun k w =>
    (List.mem_append.mp w).elim (fun y => (ok i k y).2) (fun y => (ok j k y).2)
  simpa only [tensor,List.append_nil,flat,productMinor,Matrix.of_apply,row,col] using a _ p

def evenRows (T : Finset ℕ) := 2 :: (T.image (2*·)).toList
def oddCols (T : Finset ℕ) := 1 :: T.toList

theorem odd_match (h : GoodLetters T B d) :
    MatchData (evenRows T) (oddCols T) T 2 1 (2*B) := by
  refine ⟨?_,by decide,by decide,by decide,?_⟩
  · intro i a b
    have y : i%2 = 0 := by
      rcases List.mem_cons.mp a with rfl|u
      · decide
      · obtain ⟨j,_,rfl⟩ := mem_image.mp (mem_toList.mp u)
        omega
    rcases List.mem_cons.mp b with z|z
    · omega
    have := Nat.odd_iff.mp (Nat.coprime_two_left.mp (h _ (mem_toList.mp z)).2.2.1)
    omega
  · intro i hi
    refine ⟨(h i hi).2.2.1,by simp,List.mem_cons.mpr (.inr
      (mem_toList.mpr (mem_image_of_mem _ hi))),?_,?_⟩
    · simp [oddCols,hi]
    · have := (h i hi).2.1; omega

theorem signed_obstruction (h : GoodLetters T B d) (size : 5*r ≤ T.card)
    (cost : 2*q*(T.card*(2*B)) ≤ n-n/2)
    (gap : 2*r+4*((n-n/2)^2/v)+1 ≤ q^2*((r+1)*d))
    (p : 0 < v) (a : 4*v ≤ u) (rep : MaskedProducts n (n^2/u) f) :
    n*2^r ≤ 4*s*(T.card*(2*B)+1) := by
  have y := odd_match h
  obtain ⟨k,b,t,l⟩ := translate_count (by decide : 0 < 2) n
  have x := shift_ones (products_cut rep y.disj) y.disj
    (show 2 ∈ evenRows T by simp [evenRows]) (show 1 ∈ oddCols T by simp [oddCols])
    (by decide) b t
  have z : 2*r+4*(n^2/u)+1 ≤ q^2*(2*1)*((r+1)*d) := by
    apply le_trans _ (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right (q^2)
      (show 0 < 2*1 by decide)))
    have := halved_precision (n := n) p a
    omega
  have g := matched_rank x (by simp [oddCols]) y
    (fun i w => ⟨(h i w).1,(h i w).2.1.trans (by omega),(h i w).2.2⟩) cost size z
  apply (Nat.mul_le_mul l g).trans
  rw [show 2*2*k*(s/k*(T.card*(2*B)+1)) = 4*(k*(s/k))*(T.card*(2*B)+1) by ring]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_div_le _ _))

end
end GraphCounts.BitLayer.OnePass.Cut
