import GraphCounts.SumEnvelope

/-! Compile sums over explicitly enumerated candidates, with any order. -/
namespace GraphCounts.Register.Code
open Arithmetic Mark.Joint
variable {ι κ : Type}

def measure (p : Code ι Unit) (v : ι → ℕ) := (p.out v,p.costAt v)

structure Within (p : Code ι Unit) (v : ι → ℕ) (z : ℕ × ℕ) (Q : ℕ → ℕ) : Prop where
  val : p.out v = z.1
  work : p.costAt v ≤ Q z.2

def foldCode (f : κ → Code ι Unit) : List κ → Code ι Unit
  | [] => lit 0
  | i::l => binary .add (f i) (foldCode f l)

theorem fold_measure (f : κ → Code ι Unit) (l : List κ) (v : ι → ℕ) :
    (foldCode f l).measure v = collect (l.map (fun i => (f i).measure v)) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [foldCode,List.map_cons,collect,← ih]
    simp only [measure,binary_out,binary_cost,Event.out,Op.eval]

theorem fold_spec [DecidableEq κ] {s : Finset κ} {l : List κ}
    (nd : l.Nodup) (eq : l.toFinset = s) (f : κ → Code ι Unit) (g : κ → ℕ × ℕ)
    (v : ι → ℕ) {Q} (hp : NatPolynomial Q) (h : ∀ i ∈ s, (f i).Within v (g i) Q) :
    (foldCode f l).Within v (gather s g) (sumCap Q) := by
  have e := reorder_bound nd eq (fun i => (f i).measure v) g hp
    (fun i hi => (h i hi).val) (fun i hi => (h i hi).work)
  rw [← fold_measure] at e
  exact ⟨e.1,e.2⟩

theorem all_spec [Fintype κ] (l : Enumeration κ) (f : κ → Code ι Unit)
    (g : κ → ℕ × ℕ) (v : ι → ℕ) {Q} (hp : NatPolynomial Q)
    (h : ∀ i, (f i).Within v (g i) Q) :
    (foldCode f l.data).Within v (gather Finset.univ g) (sumCap Q) := by
  classical
  exact fold_spec l.unique l.as_set f g v hp fun i _ => h i

theorem within_seq {p : Code ι Unit} {q : Code Unit Unit} {v : ι → ℕ}
    {a : ℕ × ℕ} {b : ℕ → Scalar} {Q} (hp : NatPolynomial Q)
    (h : p.Within v a Q) (g : ∀ w, q.Models w (b (w ()))) :
    (p.seq q).Within v ((b a.1).val,a.2 + cost (b a.1).log) (fun n => Q n + n) := by
  have e := g (p.run v).1
  rw [show (p.run v).1 () = a.1 from h.val] at e
  constructor
  · rw [seq_out]; exact e.val
  · rw [seq_cost]
    exact Nat.add_le_add (h.work.trans (Decode.Row.poly_mono hp (Nat.le_add_right _ _)))
      (e.work.trans (Nat.le_add_left _ _))

end GraphCounts.Register.Code
