import GraphCounts.PrimeCut

namespace GraphCounts.BitLayer.OnePass.Cut
open Finset

def bins (X : ℕ) := (range (X+1)).filter fun t =>
  0 < t ∧ ∀ p : Fin (t+1), Nat.Prime p.val → p.val ∣ t → p.val*t ≤ X

abbrev Bucket (X n : ℕ) := ↥(bins X) → Fin (n+1)

def pack (X n : ℕ) (H : History) : Bucket X n := fun t =>
  ⟨min n ((tails H).count t.val),by omega⟩

structure Small (X n : ℕ) (H : History) : Prop where
  length : H.length ≤ n
  ok : ∀ w ∈ H, Valid w ∧ w ≠ [] ∧ w.prod ≤ X

variable {H J : History} {X n p : ℕ} {q : Word}

theorem tail_mem (h : Small X n H) {t : ℕ} (e : t ∈ tails H) : t ∈ bins X := by
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp e)
  obtain ⟨a,b,c⟩ := h.ok w hw
  cases w with
  | nil => contradiction
  | cons x w =>
    have l := (head_prime a).pos
    have u := tail_valid a
    rw [List.prod_cons] at c
    have s := (Nat.le_mul_of_pos_left w.prod l).trans c
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le s),
      List.prod_pos (fun i hi => (u.1 i hi).pos),?_⟩
    intro y hy dy
    exact (Nat.mul_le_mul_right w.prod ((List.pairwise_cons.mp a.2).1 y.val
      (prime_factor u hy dy))).trans c

theorem pack_eq (h : Small X n H) (g : Small X n J) (e : pack X n H = pack X n J) :
    tails H = tails J := by
  apply Multiset.ext.mpr
  intro x
  by_cases t : x ∈ bins X
  · have l (A : History) (z : Small X n A) : (tails A).count x ≤ n := by
      apply (Multiset.count_le_card _ _).trans
      simpa [tails] using z.length
    have a := congrArg Fin.val (congrFun e ⟨x,t⟩)
    simpa only [pack,min_eq_right (l H h),min_eq_right (l J g)] using a
  · rw [Multiset.count_eq_zero_of_notMem (fun u => t (tail_mem h u)),
      Multiset.count_eq_zero_of_notMem (fun u => t (tail_mem g u))]

theorem small_rest (h : Small X n H) (p : ℕ) : Small X n (rest p H) :=
  ⟨(List.length_filter_le _ _).trans h.length,fun _ u => h.ok _ (List.mem_filter.mp u).1⟩

theorem small_ties (h : Small X n H) (l : left (p::q) H) : Small X n (ties p H) := by
  constructor
  · rw [ties,List.length_map]
    exact (List.length_filter_le _ _).trans h.length
  intro w hw
  have a := tied_left l w hw
  refine ⟨a.1,fun u => ?_,?_⟩
  · have := a.2
    rw [u] at this
    cases List.lex_lt.mpr this
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
  obtain ⟨b,c,d⟩ := h.ok v (List.mem_filter.mp hv).1
  cases v with
  | nil => contradiction
  | cons x v => exact (Nat.le_mul_of_pos_left _ (head_prime b).pos).trans d

end GraphCounts.BitLayer.OnePass.Cut
