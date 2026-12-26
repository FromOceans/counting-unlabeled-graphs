import GraphCounts.WidthSupply

/-! Uniform bounded filling lemma. A gap can be increased by one
period without changing the required residue. Divide that length
into one hundred nearly equal integers and split each into two
available widths. -/
namespace GraphCounts.BitLayer.Compact
open Finset Triangle Taper

def blocked (d : ℕ) (used : ℕ → ℕ) :=
  (Icc 1 (d/10)).filter (fun w => d/2-pad d < used w + 200)

variable {d : ℕ} {used : ℕ → ℕ}

theorem blocked_le (a : 10000 ≤ d) (b : 500000*pad d ≤ d)
    (c : ∑ w ∈ Icc 1 (d/10), used w ≤ 400*d*pad d) :
    (blocked d used).card ≤ 1600*pad d := by
  have e : ∑ _ ∈ blocked d used, d ≤ ∑ w ∈ blocked d used, 4*used w := by
    apply sum_le_sum
    intro w hw
    have := (mem_filter.mp hw).2
    omega
  rw [sum_const,smul_eq_mul,← mul_sum] at e
  have g : ∑ w ∈ blocked d used, used w ≤ 400*d*pad d :=
    (sum_le_sum_of_subset (filter_subset _ _)).trans c
  apply Nat.le_of_mul_le_mul_right _ (show 0 < d by omega)
  nlinarith only [e,g]

theorem split_gap {s : Finset ℕ} {x : ℕ} (b : 2*s.card+1 < x) :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i+j = x ∧ i ∉ s ∧ j ∉ s := by
  have e : ¬Ico 1 x ⊆ s ∪ s.image (fun i => x-i) := by
    intro h
    have l := (card_le_card h).trans (card_union_le _ _)
    rw [Nat.card_Ico] at l
    have t : (s.image (fun i => x-i)).card ≤ s.card := card_image_le
    omega
  obtain ⟨i,hi,n⟩ := not_subset.mp e
  obtain ⟨u,v⟩ := mem_Ico.mp hi
  refine ⟨i,x-i,u,by omega,by omega,fun r => n (mem_union_left _ r),?_⟩
  intro f
  exact n (mem_union_right _ (mem_image.mpr ⟨x-i,f,by omega⟩))

def ready (d : ℕ) (used : ℕ → ℕ) (w : ℕ) :=
  1 ≤ w ∧ w ≤ d/10 ∧ used w + 200 ≤ d/2-pad d

theorem available_pair {x : ℕ} (a : 10000 ≤ d) (b : 500000*pad d ≤ d)
    (c : ∑ w ∈ Icc 1 (d/10), used w ≤ 400*d*pad d)
    (l : d/50 ≤ x) (u : x ≤ d/10) :
    ∃ i j, ready d used i ∧ ready d used j ∧ i+j = x := by
  have r := blocked_le a b c
  obtain ⟨i,j,p,q,e,f,g⟩ := split_gap (s := blocked d used) (x := x) (by omega)
  have h (k : ℕ) (v : 1 ≤ k) (w : k ≤ x) (z : k ∉ blocked d used) : ready d used k := by
    refine ⟨v,by omega,le_of_not_gt fun t => z ?_⟩
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨v,by omega⟩,t⟩
  exact ⟨i,j,h i p (by omega) f,h j q (by omega) g,e⟩

/-- Even if some of the four widths coincide, each has at least 200
rounds left, enough for every occurrence in this placement. -/
theorem fill_gap {r : ℕ} (a : 10000 ≤ d) (b : 500000*pad d ≤ d)
    (c : ∑ w ∈ Icc 1 (d/10), used w ≤ 400*d*pad d) (l : r < stride d) :
    ∃ i j k m n, ready d used i ∧ ready d used j ∧ ready d used k ∧ ready d used m ∧
      n ≤ 100 ∧ (100-n)*(i+j)+n*(k+m) = r+stride d := by
  let g := r+stride d
  have u := step_le (show 1 ≤ d by omega)
  have v : 2*d < stride d := Nat.lt_size_self _
  have h : d/50 ≤ g/100 ∧ g/100+1 ≤ d/10 := by unfold g; omega
  obtain ⟨i,j,e,f,z⟩ := available_pair (x := g/100) a b c h.1 (by omega)
  obtain ⟨k,m,s,t,y⟩ := available_pair (x := g/100+1) a b c (by omega) h.2
  have w : g%100 ≤ 100 := by omega
  refine ⟨i,j,k,m,g%100,e,f,s,t,w,?_⟩
  rw [z,y]
  change _ = g
  nlinarith only [congrArg (· * (g/100)) (Nat.sub_add_cancel w),Nat.div_add_mod g 100]

end GraphCounts.BitLayer.Compact
