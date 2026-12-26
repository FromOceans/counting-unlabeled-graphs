import GraphCounts.PrimeGridCut

/-! Every order of the lengths crosses the midpoint of the product grid. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset
open scoped Classical
variable {k n W m : ℕ} {I : Axes k} {P J L : List ℕ}

theorem grid_step (g : PrimeBox I W) (P : List ℕ) (i : ℕ) :
    (sideGrid I (P++[i])).card ≤ (sideGrid I P).card + 1 := by
  let S := (vertices I).filter fun x => labelProd x = i
  have a : S.card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨u,v⟩ := mem_filter.mp hx
    obtain ⟨l,r⟩ := mem_filter.mp hy
    exact grid_label_inj g u l (v.trans r.symm)
  have b : sideGrid I (P++[i]) ⊆ sideGrid I P ∪ S := by
    intro x hx
    obtain ⟨u,v⟩ := mem_filter.mp hx
    simp only [List.mem_append,List.mem_singleton] at v
    exact mem_union.mpr (v.imp (fun e => mem_filter.mpr ⟨u,e⟩)
      (fun e => mem_filter.mpr ⟨u,e⟩))
  exact (card_le_card b).trans ((card_union_le _ _).trans (Nat.add_le_add_left a _))

theorem grid_target (g : PrimeBox I W) (L : List ℕ) (h : m ≤ (sideGrid I L).card) :
    ∃ P J, L = P ++ J ∧ (sideGrid I P).card = m := by
  induction L using List.reverseRecOn with
  | nil =>
    simp [sideGrid] at h
    exact ⟨[],[],rfl,by simp [sideGrid,h]⟩
  | append_singleton L i ih =>
    by_cases l : m ≤ (sideGrid I L).card
    · obtain ⟨P,J,e,t⟩ := ih l
      exact ⟨P,J++[i],by simp [e],t⟩
    · have := grid_step g L i
      exact ⟨L++[i],[],by simp,by omega⟩

theorem grid_split (g : PrimeBox I W) (u : L.Nodup)
    (h : ∀ x ∈ vertices I, labelProd x ∈ L) (w : 2 ≤ (vertices I).card) :
    ∃ P J, L = P ++ J ∧ P.Disjoint J ∧
      (vertices I).card ≤ 3*(sideGrid I P).card ∧
      (vertices I).card ≤ 3*(sideGrid I J).card := by
  have s : sideGrid I L = vertices I := filter_true_of_mem h
  obtain ⟨P,J,e,t⟩ := grid_target (m := (vertices I).card/2) g L
    (by rw [s]; exact Nat.div_le_self _ _)
  rw [e,List.nodup_append] at u
  have d := List.disjoint_iff_ne.mpr u.2.2
  have v : vertices I ⊆ sideGrid I P ∪ sideGrid I J := by
    intro x hx
    have l := h x hx
    rw [e,List.mem_append] at l
    exact mem_union.mpr (l.imp (fun y => mem_filter.mpr ⟨hx,y⟩)
      (fun y => mem_filter.mpr ⟨hx,y⟩))
  have b := (card_le_card v).trans (card_union_le _ _)
  exact ⟨P,J,e,d,by omega,by omega⟩

noncomputable def orderRank (n : ℕ) (L : List ℕ) :=
  (range (L.length+1)).sup fun i => (flat n (L.take i) (L.drop i)).rank

theorem grid_any_order (g : PrimeBox I W) (u : L.Nodup) (o : 1 ∈ L)
    (h : ∀ x ∈ vertices I, labelProd x ∈ L) (w : 2 ≤ (vertices I).card)
    (l : 2*m*W ≤ n) (s : 9*m*axisSum I < (vertices I).card) :
    2^m ≤ orderRank n L := by
  obtain ⟨P,J,e,d,x,y⟩ := grid_split g u h w
  subst L
  have b := grid_cut g d o h x y l s
  have a : P.length ∈ range ((P++J).length+1) := by rw [mem_range,List.length_append]; omega
  apply le_trans _ (le_sup (f := fun i => (flat n ((P++J).take i) ((P++J).drop i)).rank) a)
  dsimp only
  rwa [List.take_left,List.drop_left]

end GraphCounts.BitLayer.OnePass.Cut
