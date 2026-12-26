import GraphCounts.MixedRows
import GraphCounts.CompactGraph

/-! The same digit formula works on the original compact placement
and on any complete tiling of a layer. -/
namespace GraphCounts.BitLayer.Compact
open Taper Triangle

variable {d x i h : ℕ} {R : Block}

def onStrip (r : Placed R) (b : R.covers i h) : Cell R.d :=
  ⟨⟨⟨R,r,rfl⟩,⟨R.slot i h,(R.slot_ok b).1⟩⟩,⟨i-R.t,by
    change i-R.t < R.w
    unfold Block.covers at b
    omega⟩⟩

theorem onStrip_eq (r : Placed R) (b : R.covers i h) :
    (onStrip r b).col = i ∧ (onStrip r b).altitude = h := by
  have z : (onStrip r b).col = i := Nat.add_sub_of_le b.1
  refine ⟨z,?_⟩
  rw [Cell.altitude,z]
  exact (R.slot_ok b).2

def Cell.digitAt (c : Cell d) (N : ℕ) := c.strip.R.alt c.col c.altitude N

def Informative (F : Cell d → ℕ) :=
  ∀ x y, Bounded d x → Bounded d y →
    (∀ c, Same d (F c) (c.digitAt (F c)) x y) → ∀ i < d, x i = y i

def early (c : Cell d) := c.strip.R.order c.col c.altitude

theorem early_inj (d : ℕ) : Function.Injective (early (d := d)) := by
  intro c b e
  have h := c.strip.ok.disjoint b.strip.ok c.both.1 b.both.1 e
  have g := b.both.1
  rw [← h] at g
  unfold early at e
  rw [← h] at e
  obtain ⟨i,j⟩ := c.strip.R.distinct c.both.1 g e
  exact Cell.ext i j

theorem early_limits (c : Cell d) : base d ≤ early c ∧ early c < base (d+1) := by
  simpa only [c.strip.dim,early] using c.strip.ok.limits c.both.1

theorem early_info (d : ℕ) : Informative (early (d := d)) := by
  intro x y a b o i hi
  apply exact_left a b _ hi (le_refl _)
  apply reconstruct a b
  intro S r e
  subst d
  intro j k c
  have g := o (onStrip r c)
  obtain ⟨u,v⟩ := onStrip_eq r c
  rw [early,Cell.digitAt,u,v] at g
  exact g

namespace Tiling
variable (A : Tiling d x)

theorem allowed (s : Strip d) (u : 64*(d+1)^2 ≤ x) :
    s.R.Allowed (A.rowStart s) := by
  constructor
  · intro j h
    rw [s.dim]
    exact (show 2*d ≤ x by nlinarith [Nat.zero_le (d^2)]).trans (A.start_ge _ _ h)
  · intro j h
    rw [s.dim]
    exact fun b => A.lane_start _ _ h b u

theorem info (u : 64*(d+1)^2 ≤ x) : Informative A.addr := by
  intro v w a b o i hi
  apply exact_left a b _ hi (le_refl _)
  apply reconstruct_via a b
  intro S r e
  subst d
  let s : Strip S.d := ⟨S,r,rfl⟩
  intro q f
  apply S.recover_mixed (A.allowed s u) q f
  intro j k c
  have g := o (onStrip r c)
  obtain ⟨l,t⟩ := onStrip_eq r c
  rw [A.addr_eq,Cell.digitAt,l,t] at g
  exact g

end Tiling

theorem Cell.height_bound {N : ℕ} (c : Cell d) (l : 64*(d+1)^2 ≤ N)
    (u : N+1 ≤ 2^(5*(d+1))) : skip d-pad d+c.digitAt N < N := by
  have g := c.valid.2.2.trans_le (top_bound c.valid.1)
  have p := pad_le d
  have z : Factored.shift N (Taper.col d c.strip.R.t) ≤ 5*(d+1) := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    have s : c.strip.R.t ≤ d := by have := c.strip.R.fit; have := c.strip.dim; omega
    exact (Factored.shift_bound (by nlinarith) (by unfold Taper.col; nlinarith)).trans (Nat.le_of_succ_le u)
  have v : c.digitAt N ≤ c.altitude+pad d+5*(d+1) := by
    unfold Cell.digitAt Block.alt Block.skew
    rw [c.strip.dim]
    split <;> omega
  unfold skip
  nlinarith only [l,g,p,v,two_choose (d+1),Nat.sub_le ((d+1).choose 2) (pad d),
    Nat.zero_le d,Nat.zero_le (d^2)]

end GraphCounts.BitLayer.Compact
