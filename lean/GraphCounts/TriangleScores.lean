import GraphCounts.LinkScores
import GraphCounts.TruthCells

/-! Test triangle closure by three projected binary atoms on a common triple. -/
namespace GraphCounts.Tableau.Triangle
open Finset GraphCounts.Decode.Row
inductive Edge | xy | yz | xz
  deriving DecidableEq, Fintype

def left : Edge → ℕ | .yz => 1 | _ => 0
def right : Edge → ℕ | .xy => 1 | _ => 2
def coords (e : Edge) : Finset ℕ := {left e, right e}
def triple : Finset ℕ := {0,1,2}

theorem sub (e : Edge) : coords e ⊆ triple := by
  cases e <;> decide

def allowed (b : Edge → Bool) := b .xy = true → b .yz = true → b .xz = true

def atom {m : ℕ} (s : Edge → Binary m) (e : Edge) (y : ↥(coords e) → Fin m) : Bool :=
  decide ((y ⟨left e,by simp [coords]⟩, y ⟨right e,by simp [coords]⟩) ∈ s e)

theorem projected_iff {m : ℕ} (s : Edge → Binary m) :
    (∀ u, allowed ((restriction triple coords sub).truth (atom s) u)) ↔
    ∀ x y z, (x,y) ∈ s .xy → (y,z) ∈ s .yz → (x,z) ∈ s .xz := by
  simp only [allowed, Projection.truth, restriction, atom, decide_eq_true_eq]
  constructor
  · intro h x y z
    let u : ↥triple → Fin m := fun a => if a.val = 0 then x else if a.val = 1 then y else z
    simpa [u,left,right] using h u
  · intro h u
    exact h _ _ _

/-- Every ordered role triple has a unique allowed truth partition with zero
conflict scores exactly when the whole family is triangle closed. -/
theorem triangles_iff_unique_scores {m k r : ℕ} [NeZero m] (hm : m ≤ r)
    (s : Role k → Role k → Binary m)
    (width : 2*(2+1)*(m^3*m^2+1) ≤ GraphCounts.Decode.Row.denominator r) :
    Triangles s ↔ ∀ i j l : Role k,
      let t : Edge → Binary m := fun | .xy => s i j | .yz => s j l | .xz => s i l
      ∃! g : (↥triple → Fin m) → {v : Edge → Bool // allowed v}, ∀ v e,
        GraphCounts.Decode.G (encoded (labelAt hm) triple (truthCell triple allowed g v) (extendRow triple))
          (encoded (labelAt hm) (coords e) (opposite coords (atom t) e (v.val e)) (extendRow (coords e))) /
          floorProduct (fun a => (searchBand r m a).1) (coords e) = 0 := by
  unfold Triangles
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  apply forall_congr'
  intro l
  let t : Edge → Binary m := fun | .xy => s i j | .yz => s j l | .xz => s i l
  apply (projected_iff t).symm.trans
  apply universal_iff_unique_zero
  intro e
  have hc : (coords e).card = 2 := by cases e <;> decide
  simpa only [hc,show triple.card = 3 by decide] using width

end GraphCounts.Tableau.Triangle
