import GraphCounts.CompactOrders

/-! Cut the height axis at the two endpoints of each column.
Each nonempty interval of live cells is a rectangle. -/
namespace GraphCounts.BitLayer.Compact
open Taper Triangle Finset

def edges (d : ℕ) := (range d).image (zeros d) ∪ (range d).image (top d)
def passed (d h : ℕ) := ((edges d).filter (· < h)).card
def area (d h : ℕ) := ∑ i ∈ range d, (min h (top d i) - zeros d i)
def reserve (d : ℕ) := (2*pad d+2)*stride d
def base (d : ℕ) := 64*(d+1)^2 + total d + ∑ j ∈ range d, 2*j*reserve j
def atHeight (d h : ℕ) := base d + area d h + passed d h*reserve d
def endAt (d h : ℕ) (f : ℕ → ℕ) := ((range d).filter (fun j => f j ≤ h)).card

structure Placed (R : Block) : Prop where
  lo : R.u ∈ edges R.d
  hi : R.v ∈ edges R.d
  gap : ∀ e ∈ edges R.d, R.u < e → R.v ≤ e
  first : R.t = endAt R.d R.u (top R.d)
  last : R.t+R.w = endAt R.d R.u (zeros R.d)
  start : R.start = atHeight R.d R.u

variable {d h i j k : ℕ} {R S : Block}

theorem edge_zero (a : i < d) : zeros d i ∈ edges d :=
  mem_union_left _ (mem_image_of_mem _ (mem_range.mpr a))

theorem edge_top (a : i < d) : top d i ∈ edges d :=
  mem_union_right _ (mem_image_of_mem _ (mem_range.mpr a))

theorem edges_le (d : ℕ) : (edges d).card ≤ 2*d := by
  apply (card_union_le _ _).trans
  exact (Nat.add_le_add (card_image_le.trans_eq (card_range _))
    (card_image_le.trans_eq (card_range _))).trans_eq (two_mul d).symm

theorem end_iff {f : ℕ → ℕ} (m : Monotone f) (a : i < d) :
    i < endAt d h f ↔ f i ≤ h := by
  constructor
  · intro b
    by_contra! u
    have e : (range d).filter (fun j => f j ≤ h) ⊆ range i := by
      intro j hj
      exact mem_range.mpr (lt_of_not_ge fun v => (not_le_of_gt u)
        ((m v).trans (mem_filter.mp hj).2))
    exact (not_le_of_gt b) ((card_le_card e).trans_eq (card_range _))
  · intro b
    have e : range (i+1) ⊆ (range d).filter (fun j => f j ≤ h) := by
      intro j hj
      have := mem_range.mp hj
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),(m (by omega)).trans b⟩
    exact (card_range _).symm.trans_le (card_le_card e)

theorem base_ge (d : ℕ) : 64*(d+1)^2 ≤ base d :=
  (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)

theorem at_ge (d h : ℕ) : 2*d ≤ atHeight d h := by
  have : 2*d ≤ base d := (by nlinarith [Nat.zero_le (d^2)] : 2*d ≤ 64*(d+1)^2).trans (base_ge d)
  exact this.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))

def lowerSet (d h : ℕ) := (edges d).filter (· ≤ h)
def upperSet (d h : ℕ) := (edges d).filter (h < ·)

theorem lower_nonempty (a : i < d) (b : active d i h) : (lowerSet d h).Nonempty :=
  ⟨_,mem_filter.mpr ⟨edge_zero a,b.1⟩⟩

theorem upper_nonempty (a : i < d) (b : active d i h) : (upperSet d h).Nonempty :=
  ⟨_,mem_filter.mpr ⟨edge_top a,b.2⟩⟩

def run (a : i < d) (b : active d i h) : Block :=
  let u := (lowerSet d h).max' (lower_nonempty a b)
  let v := (upperSet d h).min' (upper_nonempty a b)
  let t := endAt d u (top d)
  let z := endAt d u (zeros d)
  have g : u ≤ h := (mem_filter.mp (max'_mem _ (lower_nonempty a b))).2
  have l : h < v := (mem_filter.mp (min'_mem _ (upper_nonempty a b))).2
  have p : t ≤ i := le_of_not_gt fun f => (not_le_of_gt b.2)
    (((end_iff (top_mono d) a).mp f).trans g)
  have q : i < z := (end_iff (zeros_mono d) a).mpr
    (le_max' (lowerSet d h) _ (mem_filter.mpr ⟨edge_zero a,b.1⟩))
  have s : z ≤ d := (card_filter_le _ _).trans_eq (card_range _)
  ⟨d,t,z-t,u,v,atHeight d u,by omega,by omega,by omega,at_ge _ _⟩

theorem runs (a : i < d) (b : active d i h) :
    Placed (run a b) ∧ (run a b).covers i h := by
  let R := run a b
  have g : R.u ∈ edges d ∧ R.u ≤ h := mem_filter.mp (max'_mem _ (lower_nonempty a b))
  have l : R.v ∈ edges d ∧ h < R.v := mem_filter.mp (min'_mem _ (upper_nonempty a b))
  have p : R.t ≤ i := le_of_not_gt fun f => (not_le_of_gt b.2)
    (((end_iff (top_mono d) a).mp f).trans g.2)
  have q : i < endAt d R.u (zeros d) := (end_iff (zeros_mono d) a).mpr
    (le_max' (lowerSet d h) _ (mem_filter.mpr ⟨edge_zero a,b.1⟩))
  have s : R.t+R.w = endAt d R.u (zeros d) := Nat.add_sub_of_le (p.trans q.le)
  refine ⟨⟨g.1,l.1,?_,rfl,s,rfl⟩,p,show i < R.t+R.w by omega,g.2,l.2⟩
  intro e he r
  apply min'_le (upperSet d h)
  apply mem_filter.mpr
  refine ⟨he,lt_of_not_ge fun f => (not_le_of_gt r) ?_⟩
  exact le_max' (lowerSet d h) _ (mem_filter.mpr ⟨he,f⟩)

theorem Placed.left (r : Placed R) (a : i < R.t) : top R.d i ≤ R.u :=
  (end_iff (top_mono _) (a.trans_le ((Nat.le_add_right _ _).trans R.fit))).mp
    (a.trans_eq r.first)

theorem Placed.right (r : Placed R) (a : R.t+R.w ≤ i) (b : i < R.d) : R.v ≤ zeros R.d i :=
  r.gap _ (edge_zero b) (lt_of_not_ge fun e => (not_lt_of_ge a)
    (((end_iff (zeros_mono _) b).mpr e).trans_eq r.last.symm))

theorem Placed.within (r : Placed R) (a : R.t ≤ i) (b : i < R.t+R.w) :
    zeros R.d i ≤ R.u ∧ R.v ≤ top R.d i := by
  have c := b.trans_le R.fit
  exact ⟨(end_iff (zeros_mono _) c).mp (b.trans_eq r.last),
    r.gap _ (edge_top c) (lt_of_not_ge fun e => (not_lt_of_ge a)
      (((end_iff (top_mono _) c).mpr e).trans_eq r.first.symm))⟩

theorem Placed.live (r : Placed R) (a : R.covers i h) : active R.d i h :=
  let g := r.within a.1 a.2.1
  ⟨g.1.trans a.2.2.1,a.2.2.2.trans_le g.2⟩

theorem Placed.unique (r : Placed R) (s : Placed S) (e : R.d = S.d) (f : R.u = S.u) :
    R = S := by
  have v : R.v = S.v := le_antisymm
    (r.gap _ (e.symm ▸ s.hi) (f.symm ▸ S.rise)) (s.gap _ (e ▸ r.hi) (f ▸ R.rise))
  have t : R.t = S.t := by rw [r.first,s.first,e,f]
  have w : R.w = S.w := by
    suffices R.t+R.w = R.t+S.w from Nat.add_left_cancel this
    rw [r.last,t, s.last,e,f]
  have m : R.start = S.start := by rw [r.start,s.start,e,f]
  cases R; cases S; simp_all only

end GraphCounts.BitLayer.Compact
