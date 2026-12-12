import GraphCounts.MarkerGroups
import GraphCounts.TriangleScores

/-! One projected Boolean clause for the endpoint and successor constraints. -/
namespace GraphCounts.Decode.Row.MarkerClause
open Finset Tableau Tables
open Tableau.Triangle (triple)

inductive Atom | firstY | lastX | succXY | ltXY | ltXZ | ltZY
  deriving DecidableEq, Fintype

def coords : Atom → Finset ℕ
  | .firstY => {1}
  | .lastX => {0}
  | .succXY | .ltXY => {0,1}
  | .ltXZ => {0,2}
  | .ltZY => {2,1}

theorem sub (i : Atom) : coords i ⊆ triple := by cases i <;> decide

def allow (v : Atom → Bool) :=
  (v .firstY = true → v .ltXY ≠ true) ∧
  (v .lastX = true → v .ltXY ≠ true) ∧
  (v .succXY = true → v .ltXY = true) ∧
  (v .succXY = true → v .ltXZ = true → v .ltZY ≠ true)

variable {d : ℕ} (b : Markers (d+1)) (s : Binary (d+1))

def atom : (i : Atom) → (↥(coords i) → Fin (d+1)) → Bool
  | .firstY, u => decide (u ⟨1,by decide⟩ ∈ b.first)
  | .lastX, u => decide (u ⟨0,by decide⟩ ∈ b.last)
  | .succXY, u => decide ((u ⟨0,by decide⟩,u ⟨1,by decide⟩) ∈ b.succ)
  | .ltXY, u => decide ((u ⟨0,by decide⟩,u ⟨1,by decide⟩) ∈ s)
  | .ltXZ, u => decide ((u ⟨0,by decide⟩,u ⟨2,by decide⟩) ∈ s)
  | .ltZY, u => decide ((u ⟨2,by decide⟩,u ⟨1,by decide⟩) ∈ s)

theorem projected_iff :
    (∀ u, allow ((restriction triple coords sub).truth (atom b s) u)) ↔
      MarkerGroups.compatible b s := by
  simp only [allow,Projection.truth,restriction,atom,Ne,decide_eq_true_eq]
  constructor
  · intro h
    let row (x y z : Fin (d+1)) : ↥triple → Fin (d+1) :=
      fun a => if a.val = 0 then x else if a.val = 1 then y else z
    refine ⟨fun y hy x => ?_,fun x hx y => ?_,fun x y e => ?_,fun x y z e l => ?_⟩
    · exact (h (row x y x)).1 hy
    · exact (h (row x y x)).2.1 hx
    · exact (h (row x y x)).2.2.1 e
    · exact (h (row x y z)).2.2.2 e l
  · rintro ⟨f,l,a,gap⟩ u
    exact ⟨fun e => f _ e _,fun e => l _ e _,a _ _,fun e => gap _ _ _ e⟩

variable {c t K : ℕ} {T : Tables c t K} (a : MarkerGroups T (d+1))

theorem check_unique_iff {g n u} (fit : (T.layout (d+1)).Fits n u g)
    (h : StrictOrderTable s) :
    (a.check u = true ∧ ∃! f : (↥triple → Fin (d+1)) → {v // allow v},
      (restriction triple coords sub).Consistent (atom (a.read g) s) allow f) ↔
      a.read g = markers h := by
  rw [← Projection.unique_extension,projected_iff]
  exact a.check_iff fit h

/-- The common radius for three coordinates covers all six projections. -/
theorem check_scores_iff {g n u} (fit : (T.layout (d+1)).Fits n u g)
    (h : StrictOrderTable s) (hk : 3 ≤ K) :
    let hm := common_ge (d+1) K
    (a.check u = true ∧ ∃! f : (↥triple → Fin (d+1)) → {v // allow v}, ∀ v i,
      G (encoded (labelAt hm) triple (truthCell triple allow f v) (extendRow triple))
        (encoded (labelAt hm) (coords i) (opposite coords (atom (a.read g) s) i (v.val i))
          (extendRow (coords i))) /
        floorProduct (fun j => (searchBand (commonRadius (d+1) K) (d+1) j).1) (coords i) = 0) ↔
      a.read g = markers h := by
  intro hm
  rw [← a.check_iff fit h,← projected_iff]
  apply and_congr_right
  intro _
  apply Iff.symm
  apply universal_iff_unique_zero
  intro i
  have hc : (coords i).card ≤ K := le_trans (by cases i <;> decide : (coords i).card ≤ 3) hk
  have ht : triple.card ≤ K := by simpa only [show triple.card = 3 by decide] using hk
  apply le_trans _ (denominator_bounds (commonRadius (d+1) K)).1.le
  apply le_trans _ (Nat.le_add_left _ _)
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.add_le_add_right hc 1))
    (Nat.add_le_add_right (Nat.mul_le_mul (Nat.pow_le_pow_right (Nat.succ_pos d) ht)
      (Nat.pow_le_pow_right (Nat.succ_pos d) hc)) 1)

end GraphCounts.Decode.Row.MarkerClause
