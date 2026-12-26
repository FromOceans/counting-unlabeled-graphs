import GraphCounts.SparseSlots

namespace GraphCounts.BitLayer.Sparse
open Finset

/-- At most one digit per order, by construction. -/
structure Plan where
  orders : Finset ℕ
  digit : ℕ → ℕ

namespace Plan
def empty : Plan := ⟨∅,fun _ => 0⟩
def join (P Q : Plan) : Plan :=
  ⟨P.orders ∪ Q.orders,fun N => if N ∈ P.orders then P.digit N else Q.digit N⟩
def Fits (P : Plan) (l h : ℕ) := ∀ N ∈ P.orders, l ≤ N ∧ N < h
def Replies (P : Plan) (r : ℕ → ℕ) :=
  ∀ N ∈ P.orders, r N = bit (N.factorial * a N) (P.digit N)

variable {P Q : Plan} {l m n : ℕ}

theorem fits_join (p : P.Fits l m) (q : Q.Fits m n) (u : l ≤ m) (v : m ≤ n) :
    (P.join Q).Fits l n := by
  intro N h
  rcases mem_union.mp h with e|e
  · have := p _ e; omega
  · have := q _ e; omega

theorem separate (p : P.Fits l m) (q : Q.Fits m n) : Disjoint P.orders Q.orders := by
  apply disjoint_left.mpr
  intro N h k
  exact (not_lt_of_ge (q N k).1) (p N h).2

theorem join_card (p : P.Fits l m) (q : Q.Fits m n) :
    (P.join Q).orders.card = P.orders.card + Q.orders.card :=
  card_union_of_disjoint (separate p q)

theorem join_replies {r : ℕ → ℕ} (p : P.Fits l m) (q : Q.Fits m n)
    (h : (P.join Q).Replies r) : P.Replies r ∧ Q.Replies r := by
  constructor
  · intro N e
    simpa only [join,if_pos e] using h N (mem_union.mpr (.inl e))
  · intro N e
    have ne : N ∉ P.orders := fun u => disjoint_left.mp (separate p q) u e
    simpa only [join,if_neg ne] using h N (mem_union.mpr (.inr e))

end Plan

variable {D : ℕ}
def onePlan (S : Finset (Fin (D+1))) (d u t start : ℕ) : Plan :=
  ⟨sampleSet S t start,fun N =>
    let j := ((ask (mask t S) t start (N-start)).map Fin.val).getD 0
    cut N d + (skip d + (u+j))⟩

theorem one_fits (S : Finset (Fin (D+1))) (d u t start : ℕ) :
    (onePlan S d u t start).Fits start (start+slots S t start) :=
  fun _ h => sample_bounds h

theorem one_sample {d u t start : ℕ} {S : Finset (Fin (2*d+1))} {r : ℕ → ℕ}
    (hd : 1 ≤ d) (hl : 64*(d+1)^2 ≤ start)
    (hu : start+slots S t start ≤ 2^(5*(d+1))) (hh : skip d + (u+t) ≤ start)
    (hr : (onePlan S d u t start).Replies r)
    (i : ℕ) (hi : i < t*(2*d+1)) (j : Fin t) (e : ask (mask t S) t start i = some j) :
    r (start+i) = bit (binEval (Short.reduced d) (2*d) (start+i)) (u+j.val) := by
  have h : i ∈ positions S t start := mem_filter.mpr ⟨mem_range.mpr hi,by simp [e]⟩
  have p := hr (start+i) (mem_image.mpr ⟨i,h,rfl⟩)
  have lt := below_slots hi e
  simp only [onePlan,Nat.add_sub_cancel_left,e,Option.map_some,Option.getD_some] at p
  exact p.trans (isolated hd (by omega) (by omega) (by omega))

end GraphCounts.BitLayer.Sparse
