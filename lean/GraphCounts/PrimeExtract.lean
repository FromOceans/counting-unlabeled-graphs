import GraphCounts.PrimePaint

/-! From many crossings with unrelated prime pairs to a large
rational minor. Only coprimality inside each pair is assumed. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset

structure PrimeEdges (P J : List ℕ) (T : Finset ℕ) (a b : ℕ → ℕ) (q W : ℕ) : Prop where
  disj : P.Disjoint J
  pos : ∀ i ∈ T, 0 < i
  left : ∀ i ∈ T, Nat.Prime (a i) ∧ ¬ a i ∣ i ∧ a i*i ∈ P ∧
    shortSafe (a i*i) ∧ a i*i ≤ W
  right : ∀ i ∈ T, Nat.Prime (b i) ∧ ¬ b i ∣ i ∧ b i*i ∈ J ∧
    shortSafe (b i*i) ∧ b i*i ≤ W
  sparse : ∀ i ∈ T, 4*i.primeFactors.card ≤ q

def address (W i : ℕ) : Fin (W+1) := ⟨min W i,by omega⟩

theorem address_inj {W i j : ℕ} (x : i ≤ W) (y : j ≤ W)
    (z : address W i = address W j) : i = j := by
  simpa [address,min_eq_right x,min_eq_right y] using congrArg Fin.val z

theorem safe_odd {x : ℕ} (h : shortSafe x) : ¬2 ∣ x := by
  intro d
  have := h 2 (by decide) (by decide)
  rw [Nat.gcd_eq_right d] at this
  contradiction

variable {P J : List ℕ} {T : Finset ℕ} {a b : ℕ → ℕ} {q n W m : ℕ}

theorem select_edges (g : PrimeEdges P J T a b q W) (p : 2 ≤ q) :
    ∃ U ⊆ T, T.card ≤ 2*q*q*U.card ∧
      ∀ D ⊆ U, Crossing P J D (fun i => a i*i) (fun i => b i*i) := by
  let F := fun i : ℕ => i.primeFactors.image (address W)
  have lim (i : ℕ) (hi : i ∈ T) :
      address W (a i) ≠ address W (b i) ∧ address W (a i) ∉ F i ∧
      address W (b i) ∉ F i ∧ 4*(F i).card ≤ q := by
    obtain ⟨x,l,u,_,h⟩ := g.left i hi
    obtain ⟨y,r,v,_,k⟩ := g.right i hi
    have c := (Nat.le_mul_of_pos_right _ (g.pos i hi)).trans h
    have d := (Nat.le_mul_of_pos_right _ (g.pos i hi)).trans k
    have f : i ≤ W := (Nat.le_mul_of_pos_left _ x.pos).trans h
    have e (z : ℕ) (hz : z ≤ W) (a : ¬z ∣ i) : address W z ∉ F i := by
      intro h'
      obtain ⟨j,hj,eq⟩ := mem_image.mp h'
      have t := Nat.dvd_of_mem_primeFactors hj
      have := address_inj ((Nat.le_of_dvd (g.pos i hi) t).trans f) hz eq
      exact a (this ▸ t)
    refine ⟨?_,e _ c l,e _ d r,(Nat.mul_le_mul_left 4 card_image_le).trans (g.sparse _ hi)⟩
    intro z
    exact g.disj ((address_inj c d z) ▸ u) v
  obtain ⟨U,h,c,w⟩ := paint_select T (fun i => address W (a i)) (fun i => address W (b i)) F p lim
  refine ⟨U,h,c,?_⟩
  intro D sub
  have d := sub.trans h
  refine ⟨g.disj,fun i hi => g.pos i (d hi),?_,?_,?_,?_⟩
  · intro i hi
    obtain ⟨l,_,u,y,_⟩ := g.left i (d hi)
    exact ⟨Nat.mul_pos l.pos (g.pos i (d hi)),u,y⟩
  · intro i hi
    obtain ⟨l,_,u,y,_⟩ := g.right i (d hi)
    exact ⟨Nat.mul_pos l.pos (g.pos i (d hi)),u,y⟩
  · intro i hi
    have x := safe_odd (g.left i (d hi)).2.2.2.1
    have y := safe_odd (g.right i (d hi)).2.2.2.1
    omega
  · intro i hi j hj
    have x := (g.left i (d hi)).1
    have y := (g.right j (d hj)).1
    obtain ⟨ne,r,_⟩ := w i (sub hi) j (sub hj)
    have l := (w j (sub hj) i (sub hi)).2.2
    have z := (Nat.coprime_primes x y).mpr (fun e => ne (congrArg (address W) e))
    have k := x.coprime_iff_not_dvd.mpr (fun e => r (mem_image_of_mem _
      (Nat.mem_primeFactors.mpr ⟨x,e,(g.pos j (d hj)).ne'⟩)))
    have s := y.coprime_iff_not_dvd.mpr (fun e => l (mem_image_of_mem _
      (Nat.mem_primeFactors.mpr ⟨y,e,(g.pos i (d hi)).ne'⟩)))
    rw [Nat.Coprime.gcd_mul_left_cancel _ (z.mul_right k),
      Nat.Coprime.gcd_mul_left_cancel_right _ s]

theorem extract_minor (g : PrimeEdges P J T a b q W) (p : 2 ≤ q) (l : 24 ≤ n)
    (o : 1 ∈ P ++ J) (t : 2 ∈ P ++ J) (s : 3 ∈ P ++ J)
    (r : 2*q*q*m ≤ T.card) (c : 8*m*W ≤ n) : 2^m ≤ (flat n P J).rank := by
  obtain ⟨U,h,d,w⟩ := select_edges g p
  have v : m ≤ U.card := Nat.le_of_mul_le_mul_left (r.trans d) (by positivity)
  obtain ⟨D,y,z⟩ := exists_subset_card_eq v
  rw [← z] at c ⊢
  apply cross_subsets (w D y) l o t s _ c
  exact fun i hi => ⟨(g.left i (h (y hi))).2.2.2.2,(g.right i (h (y hi))).2.2.2.2⟩

end GraphCounts.BitLayer.OnePass.Cut
