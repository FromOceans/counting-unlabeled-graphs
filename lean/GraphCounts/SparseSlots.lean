import GraphCounts.SparseFrame

/-! Real logarithms in the proof of the bound do not enter the selector. -/
namespace GraphCounts.BitLayer.Sparse
open Finset
variable {D t start i : ℕ} {S : Finset (Fin (D+1))}

def positions (S : Finset (Fin (D+1))) (t start : ℕ) :=
  (range (t*(D+1))).filter fun j => (ask (mask t S) t start j).isSome

def slots (S : Finset (Fin (D+1))) (t start : ℕ) :=
  (positions S t start).sup Nat.succ

theorem positions_card (S : Finset (Fin (D+1))) (t start : ℕ) :
    (positions S t start).card = t*S.card := by
  rw [positions,← reads_count,exact_cost _ (mask_le t S),mask_size]

theorem slots_le (S : Finset (Fin (D+1))) (t start : ℕ) :
    slots S t start ≤ t*(D+1) := by
  apply Finset.sup_le_iff.mpr
  intro j h
  exact mem_range.mp (mem_filter.mp h).1

theorem slots_tight (S : Finset (Fin (D+1))) (t : ℕ) (large : D < start) :
    slots S t start ≤ extent S t start := by
  apply Finset.sup_le_iff.mpr
  intro i hi
  have hw : 1 ≤ S.card := by
    have e := card_pos.mpr (show (positions S t start).Nonempty from ⟨_,hi⟩)
    rw [positions_card] at e
    exact Nat.pos_of_mul_pos_left e
  have h := (mem_filter.mp hi).2
  cases a : ask (mask t S) t start i with
  | none => simp [a] at h
  | some j => exact request_lt large hw a

theorem below_slots (hi : i < t*(D+1)) {j : Fin t}
    (a : ask (mask t S) t start i = some j) : i < slots S t start := by
  have e : i ∈ positions S t start := mem_filter.mpr ⟨mem_range.mpr hi,by simp [a]⟩
  exact le_sup (f := Nat.succ) e

def sampleSet (S : Finset (Fin (D+1))) (t start : ℕ) :=
  (positions S t start).image (fun i => start+i)

theorem sample_card (S : Finset (Fin (D+1))) (t start : ℕ) :
    (sampleSet S t start).card = t*S.card := by
  rw [sampleSet,card_image_of_injective _ (by intro a b h; exact Nat.add_left_cancel h),
    positions_card]

theorem sample_bounds {N : ℕ} (h : N ∈ sampleSet S t start) :
    start ≤ N ∧ N < start+slots S t start := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp h
  have a : j < slots S t start := le_sup (f := Nat.succ) hj
  omega

end GraphCounts.BitLayer.Sparse
