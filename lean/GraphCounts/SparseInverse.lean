import GraphCounts.SparseRuns

namespace GraphCounts.BitLayer.Sparse
open Finset

variable {D t start : ℕ}

def runCount (S : Finset (Fin (D+1))) := (starts (S.image Fin.val)).card

theorem covered_runs (S : Finset (Fin (D+1))) : Covered S (runCount S+1) := by
  intro p hp
  let A := S.image Fin.val
  have u : p.val ∈ A := mem_image_of_mem _ hp
  have e : A.card = S.card := card_image_of_injective S Fin.val_injective
  have pos := card_pos.mpr (show A.Nonempty from ⟨_,u⟩)
  obtain ⟨R,c,n,good,full⟩ := decompose (A.erase p.val)
  refine ⟨R,c.trans (erase_starts A _),?_,?_,?_⟩
  · rw [n,card_erase_of_mem u]
    omega
  · intro q hq
    obtain ⟨l,sub⟩ := good _ hq
    have h := sub (mem_Ico.mpr (show q.1 ≤ q.1+q.2-1 ∧ q.1+q.2-1 < q.1+q.2 by omega))
    obtain ⟨s,_,hs⟩ := mem_image.mp (mem_erase.mp h).2
    refine ⟨by omega,?_⟩
    by_contra! v
    exact (mem_erase.mp (sub (mem_Ico.mpr v))).1 rfl
  · intro s hs ne
    exact full _ (mem_erase.mpr ⟨fun h => ne (Fin.ext h),mem_image_of_mem _ hs⟩)

def lossBound (S : Finset (Fin (D+1))) (t start : ℕ) :=
  (runCount S+1)*D.size + (start+t*S.card).size

theorem detects_runs (S : Finset (Fin (D+1))) (t : ℕ) (large : D < start)
    (hw : 1 ≤ S.card) : Detects S t start (lossBound S t start) := by
  intro l hl b hb x hx h
  let T := start+l*S.card+S.card-1
  have lo : D+S.card ≤ T := by unfold T; omega
  have hi : T ≤ start+t*S.card := by
    have u := Nat.mul_le_mul_right S.card (show l+1 ≤ t from hl)
    rw [Nat.succ_mul] at u
    unfold T
    omega
  apply inverse_dvd (covered_runs S) hx lo hi
  · unfold lossBound at hb; omega
  intro i he
  let j : Fin S.card := ⟨S.card-1-i,by omega⟩
  have q := h j
  rw [rows,show start+(l*S.card+j.val) = T-i by unfold T j; dsimp; omega] at q
  rwa [lossBound,show b+((runCount S+1)*D.size+(start+t*S.card).size)+1 =
    (runCount S+1)*D.size+(start+t*S.card).size+(b+1) by omega] at q

/-- No assumption on the shape of the degree set, other than nonemptiness. -/
theorem rectangle_finish {S : Finset (Fin (D+1))} (large : D < start) (hw : 1 ≤ S.card)
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) {b : ℕ} (bt : b ≤ t)
    (cutoff : (S.card:ℝ)/(rate (lossBound S t start) r)^t +
      S.card*r^t/r^(lossBound S t start) < r^b) :
    remain S t start (window S t b) = ⊥ ∧
    reads (List.finRange (D+1)) (diagonal t (mask t S)) (rows D t start) (window S t b) =
      t*S.card := by
  have e := rectangle_done (detects_runs S t large hw) hw hr hr' bt cutoff
  exact ⟨e,rectangle_cost e⟩

end GraphCounts.BitLayer.Sparse
