import GraphCounts.PrimeExtract
import Mathlib.Analysis.SpecialFunctions.Exp

/-! A finite collection of paths, with arbitrary real weights.
The occupation bound is on one product at one time, without
conditioning on the event of a crossing. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset
open scoped Classical
noncomputable section

def exchangeable (P : List ℕ) (W t a : ℕ) :=
  Nat.Prime a ∧ ¬ a ∣ t ∧ a*t ∈ P ∧ shortSafe (a*t) ∧ a*t ≤ W

def bridges (P J : List ℕ) (q W : ℕ) :=
  (Icc 1 W).filter fun t => 4*t.primeFactors.card ≤ q ∧
    ∃ a b, exchangeable P W t a ∧ exchangeable J W t b

variable {P J : List ℕ} {q W L n m : ℕ}

theorem bridges_edges (d : P.Disjoint J) (q W : ℕ) :
    ∃ a b, PrimeEdges P J (bridges P J q W) a b q W := by
  let T := bridges P J q W
  have existsPair (t : ℕ) : ∃ a b, t ∈ T → exchangeable P W t a ∧ exchangeable J W t b := by
    by_cases u : t ∈ T
    · obtain ⟨a,b,v⟩ := (mem_filter.mp u).2.2
      exact ⟨a,b,fun _ => v⟩
    · exact ⟨0,0,fun r => (u r).elim⟩
  choose a b h using existsPair
  exact ⟨a,b,d,fun _ ht => (mem_Icc.mp (mem_filter.mp ht).1).1,
    fun i hi => (h i hi).1,fun i hi => (h i hi).2,fun _ hi => (mem_filter.mp hi).2.1⟩

def Follows (P J : List ℕ) (q W L : ℕ) (x : ℕ → ℕ) :=
  x 0 ∈ P ∧ x L ∈ J ∧ (∀ i ≤ L, x i ∈ P ++ J) ∧
    ∀ i < L, x i ∈ P → x (i+1) ∈ J →
      ∃ t a b, 0 < t ∧ 4*t.primeFactors.card ≤ q ∧ x i = a*t ∧ x (i+1) = b*t ∧
        exchangeable P W t a ∧ exchangeable J W t b

theorem path_hit (d : P.Disjoint J) {x : ℕ → ℕ} (f : Follows P J q W L x) :
    ∃ z ∈ range L ×ˢ bridges P J q W ×ˢ Icc 1 W, x z.1 = z.2.2*z.2.1 := by
  obtain ⟨a,b,c,g⟩ := f
  by_contra r
  have stay (i : ℕ) (h : i ≤ L) : x i ∈ P := by
    induction i with
    | zero => exact a
    | succ i ih =>
      rcases List.mem_append.mp (c _ h) with v|v
      · exact v
      obtain ⟨t,p,s,l,u,e,_,j,k⟩ := g i h (ih (by omega)) v
      have cap := j.2.2.2.2
      have w := (Nat.le_mul_of_pos_left _ j.1.pos).trans cap
      have y := (Nat.le_mul_of_pos_right _ l).trans cap
      exact (r ⟨(i,t,p),mem_product.mpr ⟨mem_range.mpr h,mem_product.mpr
        ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨l,w⟩,u,p,s,j,k⟩,mem_Icc.mpr ⟨j.1.pos,y⟩⟩⟩,e⟩).elim
  exact d (stay L le_rfl) b

variable {ι : Type} {S : Finset ι} {path : ι → ℕ → ℕ} {wt : ι → ℝ} {B : ℝ}

def Occupancy (S : Finset ι) (path : ι → ℕ → ℕ) (wt : ι → ℝ) (L : ℕ) (B : ℝ) :=
  ∀ i < L, ∀ x, (∑ j ∈ S with path j i = x, wt j) ≤ B

theorem traffic (d : P.Disjoint J) (h : ∀ j ∈ S, Follows P J q W L (path j))
    (v : ∀ j ∈ S, 0 ≤ wt j) (u : Occupancy S path wt L B) :
    ∑ j ∈ S, wt j ≤ L * ((bridges P J q W).card * W) * B := by
  let D := range L ×ˢ bridges P J q W ×ˢ Icc 1 W
  let f := fun (z : ℕ × ℕ × ℕ) j => if path j z.1 = z.2.2*z.2.1 then wt j else 0
  have b : (∑ z ∈ D, ∑ j ∈ S, f z j) ≤ D.card • B := by
    apply sum_le_card_nsmul
    intro z hz
    unfold f
    rw [← sum_filter]
    exact u _ (mem_range.mp (mem_product.mp hz).1) _
  rw [sum_comm,nsmul_eq_mul,show D.card = L*((bridges P J q W).card * W) by
    simp [D,card_product],Nat.cast_mul,Nat.cast_mul] at b
  apply le_trans _ b
  apply sum_le_sum
  intro j hj
  obtain ⟨z,hz,e⟩ := path_hit d (h j hj)
  apply le_trans _ (single_le_sum (s := D) (f := fun r => f r j)
    (fun _ _ => by dsimp only [f]; split; exact v j hj; exact le_rfl) hz)
  exact (if_pos e).symm.le

theorem rank_from_paths (d : P.Disjoint J) (h : ∀ j ∈ S, Follows P J q W L (path j))
    (v : ∀ j ∈ S, 0 ≤ wt j) (u : Occupancy S path wt L B) (z : 0 ≤ B)
    (p : 2 ≤ q) (l : 24 ≤ n) (o : 1 ∈ P ++ J) (t : 2 ∈ P ++ J) (s : 3 ∈ P ++ J)
    (c : 8*m*W ≤ n) (mass : L * (↑(2*q*q*m) * (W : ℝ)) * B < ∑ j ∈ S, wt j) :
    2^m ≤ (flat n P J).rank := by
  obtain ⟨a,b,g⟩ := bridges_edges d q W
  apply extract_minor g p l o t s _ c
  by_contra! r
  have a' : ((bridges P J q W).card : ℝ) ≤ ↑(2*q*q*m) := by exact_mod_cast r.le
  apply (not_lt_of_ge ((traffic d h v u).trans ?_)) mass
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right a' (by positivity)) (by positivity)) z

end
end GraphCounts.BitLayer.OnePass.Cut
