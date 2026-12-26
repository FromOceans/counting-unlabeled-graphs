import GraphCounts.SparseCache

namespace GraphCounts.BitLayer.Sparse.Fast
open Finset
variable {D : ℕ}

/-- Keep a row as data until lookup. The size field prevents the runtime
from treating the producer of this record as a curried lookup function. -/
structure Saved (α : Type) where
  get : α
  length : ℕ

@[noinline] def prepare (z : Fin (D+1) → ℕ) (t start : ℕ) : Saved (ℕ → Option (Fin t)) :=
  let s := sweep z t start 0 (fun _ => 0) (fun _ => 0) (t*(D+1))
  ⟨fun i => if i < t*(D+1) then s.trace i else ask z t start i,t*(D+1)⟩

theorem prepare_eq (z : Fin (D+1) → ℕ) (t start : ℕ) : (prepare z t start).get = ask z t start := by
  funext i
  simp only [prepare]
  split
  · next h => exact (sweep_ok _ _ _ _ _ _ _).2.2 i h
  · rfl

@[noinline] def packPlan (D d u t start : ℕ) (a : ℕ → Option (Fin t)) : ℕ × Plan :=
  let points := (range (t*(D+1))).filter fun j => (a j).isSome
  let p : Plan := ⟨points.image (fun i => start+i),fun N =>
    cut N d + (skip d + (u+((a (N-start)).map Fin.val).getD 0))⟩
  (points.sup Nat.succ,p)

def placement (S : Finset (Fin (D+1))) (d u t start : ℕ) : ℕ × Plan :=
  if S = ∅ then packPlan D d u t start (fun _ => none)
  else packPlan D d u t start (prepare (mask t S) t start).get

theorem blank (D t start : ℕ) :
    ask (mask t (∅ : Finset (Fin (D+1)))) t start = fun _ => none := by
  funext i
  apply empty_ask
  apply le_bot_iff.mp
  intro x hx
  exact AddSubgroup.mem_bot.mpr (funext fun j => remain_support hx j (by simp))

theorem placement_eq (S : Finset (Fin (D+1))) (d u t start : ℕ) :
    placement S d u t start = (slots S t start,onePlan S d u t start) := by
  unfold placement
  split
  · next e =>
    subst S
    rw [← blank D t start]
    rfl
  · rw [prepare_eq]; rfl

def tax (D t u start : ℕ) (x : ℕ → ℕ) (i : ℕ) : RingAt t :=
  ↑(shortEval (fun k => x k % 2^u) D (start+i) / 2^u)

theorem tax_eq (D t u start : ℕ) (x : ℕ → ℕ) : tax D t u start x = carry D t u start x := by
  funext i
  rw [tax,shortEval_eq]
  rfl

@[noinline] def decodeRow (z : Fin (D+1) → ℕ) (u t start : ℕ) (x r : ℕ → ℕ) : Saved (Fin (D+1) → ℕ) :=
  let s := sweep z t start (digits D t u x) (tax D t u start x) r (t*(D+1))
  ⟨fun i => x i.val % 2^u + 2^u * (s.value i).val,D+1⟩

theorem decodeRow_eq (z : Fin (D+1) → ℕ) (u t start : ℕ) (x r : ℕ → ℕ) :
    (decodeRow z u t start x r).get = restore z u t start x r := by
  funext i
  simp only [decodeRow,tax_eq,(sweep_ok _ _ _ _ _ _ _).2.1]
  rfl

@[noinline] def saveRow (F : Frame) (D u t : ℕ) (S : Finset (Fin (D+1)))
    (x : ℕ → ℕ) (y : Fin (D+1) → ℕ) : Saved (ℕ → ℕ) :=
  let row := Array.ofFn fun i : Fin (D+1) =>
    if i ∈ S then F.finishAt (u+t) i.val (y i) else x i.val
  ⟨fun k => if h : k < D+1 then row[k]'(by simp [row,h]) else 0,D+1⟩

@[noinline] def update (F : Frame) (D u t start : ℕ) (x r : ℕ → ℕ) : Saved (ℕ → ℕ) :=
  let S := F.active D u (u+t)
  if S = ∅ then saveRow F D u t S x (fun _ => 0)
  else saveRow F D u t S x (decodeRow (mask t S) u t start x (fun i => r (start+i))).get

theorem update_eq (F : Frame) (D u t start : ℕ) (x r : ℕ → ℕ) :
    (update F D u t start x r).get = F.pass D u t start x r := by
  funext k
  by_cases h : F.active D u (u+t) = ∅
  · simp [update,saveRow,h,Frame.pass]
  · simp [update,saveRow,h,decodeRow_eq,Frame.pass]

end GraphCounts.BitLayer.Sparse.Fast
