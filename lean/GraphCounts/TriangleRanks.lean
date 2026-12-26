import GraphCounts.TriangleParameters

/-! Number all tickets consecutively by deficit, support, and bit.
The resulting query list contains no placeholders. -/
namespace GraphCounts.BitLayer.Triangle
open Finset
open Taper (zeros)

def first (d i : ℕ) := total d + ∑ j ∈ range i, width d j
def rank (d i h : ℕ) := first d i + (h - zeros d i)

theorem first_step (d i : ℕ) : first d (i+1) = first d i + width d i := by
  rw [first,first,sum_range_succ,add_assoc]

theorem first_mono (d : ℕ) : Monotone (first d) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [first_step]
  exact Nat.le_add_right _ _

theorem first_last (d : ℕ) : first d d = total (d+1) := by
  rw [total,sum_range_succ]
  rfl

theorem total_mono : Monotone total := by
  apply monotone_nat_of_le_succ
  intro d
  rw [← first_last]
  exact Nat.le_add_right _ _

theorem total_ge (d : ℕ) : d ≤ total d+1 := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases u : d = 0
    · omega
    have a : 0 < d := by omega
    have e : zeros d 0 < top d 0 := by
      have := Taper.zeros_le a
      simp only [top,Taper.beginAt,if_neg (Nat.succ_ne_zero _),Taper.extra]
      omega
    have w : 0 < bits d := (Nat.sub_pos_of_lt e).trans_le (single_le_sum
      (f := width d) (fun _ _ => Nat.zero_le _) (mem_range.mpr a))
    rw [show total (d+1) = total d+bits d from sum_range_succ _ _]
    omega

theorem within {d i k : ℕ} (b : i < d) (e : first d i ≤ k ∧ k < first d (i+1)) :
    total d ≤ k ∧ k < total (d+1) :=
  ⟨(Nat.le_add_right _ _).trans e.1,e.2.trans_le ((first_mono d b).trans_eq (first_last _))⟩

theorem in_slot {d i h : ℕ} (a : active d i h) :
    first d i ≤ rank d i h ∧ rank d i h < first d (i+1) := by
  rw [first_step,rank,width]
  unfold active at a
  omega

theorem rank_lt {m d i h : ℕ} (v : d < m) (b : i < d) (a : active d i h) :
    rank d i h < total m :=
  (within b (in_slot a)).2.trans_le (total_mono v)

theorem unique {d i k e j : ℕ} (b : i < d) (a : first d i ≤ k ∧ k < first d (i+1))
    (c : j < e) (u : first e j ≤ k ∧ k < first e (j+1)) : d = e ∧ i = j := by
  obtain ⟨l,r⟩ := within b a
  obtain ⟨x,y⟩ := within c u
  have f : d = e := by
    rcases lt_trichotomy d e with g|g|g
    · exact False.elim ((not_lt_of_ge ((total_mono g).trans x)) r)
    · exact g
    · exact False.elim ((not_lt_of_ge ((total_mono g).trans l)) y)
  subst e
  refine ⟨rfl,?_⟩
  rcases lt_trichotomy i j with g|g|g
  · exact False.elim ((not_lt_of_ge ((first_mono d g).trans u.1)) a.2)
  · exact g
  · exact False.elim ((not_lt_of_ge ((first_mono d g).trans a.1)) u.2)

def orderAt (k : ℕ) :=
  ∑ d ∈ range (k+2), ∑ i ∈ range d, if first d i ≤ k ∧ k < first d (i+1)
    then sample d i (zeros d i + (k-first d i)) else 0

theorem order_rank {d i h : ℕ} (b : i < d) (a : active d i h) :
    orderAt (rank d i h) = sample d i h := by
  have u := in_slot a
  have e := (within b u).1
  have := total_ge d
  unfold orderAt
  rw [sum_eq_single_of_mem d (mem_range.mpr (by omega))]
  · rw [sum_eq_single_of_mem i (mem_range.mpr b)]
    · rw [if_pos u,rank,Nat.add_sub_cancel_left,Nat.add_sub_of_le a.1]
    · intro j hj ne
      exact if_neg (fun t => ne (unique (mem_range.mp hj) t b u).2)
  · intro s _ ne
    apply sum_eq_zero
    intro j hj
    exact if_neg (fun t => ne (unique (mem_range.mp hj) t b u).1)

def number {m : ℕ} (q : Ticket m) : Fin (total m) :=
  ⟨_,rank_lt q.1.isLt q.2.1.isLt (valid q)⟩

theorem listed {m : ℕ} (q : Ticket m) : orderAt (number q) = order q :=
  order_rank q.2.1.isLt (valid q)

theorem numbering (m : ℕ) : Function.Bijective (number (m := m)) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,by rw [ticket_card,Fintype.card_fin]⟩
  intro q r e
  apply order_inj m
  rw [← listed,← listed,e]

theorem no_repeats (m : ℕ) : Function.Injective (fun i : Fin (total m) => orderAt i.val) := by
  intro i j e
  obtain ⟨x,rfl⟩ := (numbering m).surjective i
  obtain ⟨y,rfl⟩ := (numbering m).surjective j
  exact congrArg number (order_inj m ((listed x).symm.trans (e.trans (listed y))))

end GraphCounts.BitLayer.Triangle
