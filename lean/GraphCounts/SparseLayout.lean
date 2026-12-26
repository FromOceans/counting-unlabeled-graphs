import GraphCounts.SparseBand

namespace GraphCounts.BitLayer.Sparse
open Finset

structure Layout where
  stop : ℕ
  plan : Plan
  output : (ℕ → ℕ) → ℕ → ℕ

namespace Frame
variable (F : Frame) (D : ℕ)

def prior (h : ℕ) := (range (D+1)).sup fun i =>
  max (if F.lo i < h then F.lo i else 0) (if F.hi i < h then F.hi i else 0)

theorem prior_lt (h : ℕ) : F.prior D (h+1) < h+1 := by
  apply Nat.lt_succ_of_le
  apply Finset.sup_le_iff.mpr
  intro i _
  split_ifs <;> omega

theorem prior_clean (h : ℕ) : F.Clean D (F.prior D (h+1)) (h+1) := by
  refine ⟨(prior_lt _ _ _).le,?_⟩
  intro k hk
  have e : max (if F.lo k < h+1 then F.lo k else 0)
      (if F.hi k < h+1 then F.hi k else 0) ≤ F.prior D (h+1) :=
    Finset.le_sup (f := fun i => max (if F.lo i < h+1 then F.lo i else 0)
      (if F.hi i < h+1 then F.hi i else 0)) (mem_range.mpr (Nat.lt_succ_of_le hk))
  split_ifs at e <;> omega

def extend (d u t : ℕ) (p : Layout) : Layout :=
  let S := F.active (2*d) u (u+t)
  ⟨p.stop + slots S t p.stop,
    p.plan.join (onePlan S d u t p.stop),
    fun r => F.pass (2*d) u t p.stop (p.output r) r⟩

def layout (d start : ℕ) : ℕ → Layout
  | 0 => ⟨start,Plan.empty,fun _ => F.initialRow⟩
  | h+1 =>
    let u := F.prior (2*d) (h+1)
    F.extend d u (h+1-u) (layout d start u)
termination_by h => h
decreasing_by exact prior_lt _ _ _

def top := (range (D+1)).sup F.hi

theorem le_top (i : ℕ) (h : i ≤ D) : F.hi i ≤ F.top D :=
  le_sup (f := F.hi) (mem_range.mpr (Nat.lt_succ_of_le h))

end Frame
end GraphCounts.BitLayer.Sparse
