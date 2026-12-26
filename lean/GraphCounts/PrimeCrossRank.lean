import GraphCounts.PrimeCrossing

/-! All multisets satisfying a common budget fit simultaneously.
The square submatrix is block diagonal by the left weight. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical

variable {n W : ℕ} {P J : List ℕ} {T : Finset ℕ} {A B : ℕ → ℕ} {S : Finset Histogram}

theorem cross_padded (h : Crossing P J T A B) (pad : CanPad n J)
    (sub : ∀ R ∈ S, ∀ i ∈ R.toList, i ∈ T)
    (cost : ∀ R ∈ S, 4*((scaled A R).sum+(scaled B R).sum) ≤ n) :
    S.card ≤ (flat n P J).rank := by
  classical
  obtain ⟨r,p⟩ := pad
  have chooseD (R : ↥S) := p _ (cost _ R.property)
    (cross_parity h R.val.toList (sub R.val R.property))
  choose D hd using chooseD
  let extra := fun R : Histogram => if u : R ∈ S then D ⟨R,u⟩ else []
  have e (R : Histogram) (u : R ∈ S) :
      (extra R).length = r ∧ (scaled A R).sum + (scaled B R).sum + (extra R).sum = n ∧
      ∀ i ∈ extra R, i ∈ J ∧ 1 ≤ i ∧ i ≤ 3 := by
    simp only [extra,dif_pos u]
    exact hd ⟨R,u⟩
  let K := fun R => scaled B R ++ extra R
  apply block_rank (L := scaled A) (K := K) (f := fun R => r*R.card)
  constructor
  · intro R u i hi
    have t := sub R u i hi
    have l : i ∣ A i := by
      have y := h.gcd i t i t
      rw [Nat.gcd_self] at y
      have c := Nat.gcd_dvd_left (A i) (B i)
      rwa [y] at c
    have a := Nat.le_of_dvd (h.left i t).1 l
    have y := List.le_sum_of_mem (show A i ∈ scaled A R from List.mem_map_of_mem hi)
    have := cost R u
    exact ⟨h.pos i t,by omega⟩
  · intro R u i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    have l := h.left j (sub R u j hj)
    exact ⟨l.1,l.2.1⟩
  · intro R u i hi
    rcases List.mem_append.mp hi with l|l
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp l
      have t := h.right j (sub R u j hj)
      exact ⟨t.1,t.2.1⟩
    · have t := (e R u).2.2 i l
      exact ⟨t.2.1,t.1⟩
  · exact h.disj
  · intro R u
    unfold K
    rw [List.sum_append,← add_assoc]
    exact (e R u).2.1
  · intro R u U v
    unfold K
    rw [G_symm,G_append,G_symm (scaled B U),cross_energy h R U (sub R u) (sub U v),
      short_contribution h R (sub R u) (extra U) (fun i hi => ((e U v).2.2 i hi).2),
      (e U v).1]

theorem cross_rank (h : Crossing P J T A B) (l : 24 ≤ n)
    (o : 1 ∈ P ++ J) (t : 2 ∈ P ++ J) (w : 3 ∈ P ++ J)
    (sub : ∀ R ∈ S, ∀ i ∈ R.toList, i ∈ T)
    (cost : ∀ R ∈ S, 4*((scaled A R).sum+(scaled B R).sum) ≤ n) :
    S.card ≤ (flat n P J).rank := by
  rcases padding_side l o t w with v|v
  · rw [flat_swap]
    exact cross_padded (cross_swap h) v sub (fun R u => by rw [add_comm]; exact cost R u)
  · exact cross_padded h v sub cost

theorem cross_subsets (h : Crossing P J T A B) (l : 24 ≤ n)
    (o : 1 ∈ P ++ J) (t : 2 ∈ P ++ J) (w : 3 ∈ P ++ J)
    (lim : ∀ i ∈ T, A i ≤ W ∧ B i ≤ W) (v : 8*T.card*W ≤ n) :
    2^T.card ≤ (flat n P J).rank := by
  let S := T.powerset.image Finset.val
  have count : S.card = 2^T.card := by
    rw [← card_powerset]
    exact card_image_of_injOn fun _ _ _ _ e => Finset.val_inj.mp e
  have sub (R : Histogram) (u : R ∈ S) : ∀ i ∈ R.toList, i ∈ T := by
    obtain ⟨D,y,rfl⟩ := mem_image.mp u
    exact fun i hi => mem_powerset.mp y (Multiset.mem_toList.mp hi)
  rw [← count]
  apply cross_rank h l o t w sub
  intro R u
  have b (F : ℕ → ℕ) (q : ∀ i ∈ T, F i ≤ W) : (scaled F R).sum ≤ T.card*W := by
    have z : R.toList.length ≤ T.card := by
      obtain ⟨D,y,rfl⟩ := mem_image.mp u
      simpa using card_le_card (mem_powerset.mp y)
    have aux (L : List ℕ) (a : ∀ i ∈ L, i ∈ T) : (L.map F).sum ≤ L.length*W := by
      induction L with
      | nil => simp
      | cons j L ih =>
        obtain ⟨x,g⟩ := List.forall_mem_cons.mp a
        rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm]
        exact Nat.add_le_add (ih g) (q j x)
    exact (aux R.toList (sub R u)).trans (Nat.mul_le_mul_right _ z)
  have x := b A (fun i hi => (lim i hi).1)
  have y := b B (fun i hi => (lim i hi).2)
  nlinarith

end GraphCounts.BitLayer.OnePass.Cut
