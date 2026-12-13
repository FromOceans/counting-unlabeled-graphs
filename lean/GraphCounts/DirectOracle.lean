import GraphCounts.PrimeWork

/-! Evaluate the decoder by direct lookups in a common answer prefix.
No local query sets need to be built or searched by this implementation. -/
namespace GraphCounts.Mark.Joint
open Finset Decode
variable (o : ℕ → ℕ)

theorem solve_congr (o' : ℕ → ℕ) (L : List ℕ) (n c : ℕ) (m f : ℕ → ℕ)
    (agree : ∀ i ∈ queries L n c, o i = o' i) :
    solve o L n c m f = solve o' L n c m f := by
  induction L generalizing n c f with
  | nil =>
    rw [solve,solve]
    apply congrArg (recoverWeight _ _)
    funext i
    exact agree _ (by rw [queries]; exact mem_image.mpr ⟨i,mem_univ _,rfl⟩)
  | cons d L ih =>
    rw [solve,solve]
    apply congrArg (fun v => refineStep (Plan.make n c d) v (c-m d) (d*c-f d))
    funext j
    apply ih
    intro i hi
    exact agree i (by rw [queries]; exact mem_biUnion.mpr ⟨j,mem_univ _,hi⟩)

theorem direct_eq (L : List ℕ) (n c : ℕ) (m f : ℕ → ℕ) :
    (measured o L n c m f).1 = decode L n c m f (fun i => o i.val) := by
  rw [measured_eq,decode]
  apply solve_congr
  intro i hi
  simp [hi]

def directDigit (n c t : ℕ) (L : List ℕ) (m f : ℕ → ℕ) (i : ℕ) :=
  let z := (measured o (dilate t L) (t*n) c (multAt t m) (sumAt t f)).1
  (z * (n.factorial * t^c) / ((t*n).factorial * 2^((t/2)*(2*c-f 2))) / (2^t)^i) % (2^t)

theorem digit_eq (n c t : ℕ) (L : List ℕ) (m f : ℕ → ℕ) (i : ℕ) :
    directDigit o n c t L m f i = unweighted n c t L m f (fun q => o q.val) i := by
  simp only [directDigit,direct_eq,unweighted]

end GraphCounts.Mark.Joint

namespace GraphCounts.Decode
open Finset Mark.Joint
variable {k : ℕ} (o : ℕ → ℕ) (n : Fin k → ℕ) (u : Target k)

def directMerged :=
  let N := planSize n
  let t := stretchFactor N
  ∑ j : Fin (N+1),
    let s := u.select (tagsFor n) (indices k) (full (marks n) N j.val)
    ∑ i ∈ s.cells, directDigit o N j.val t (marks n) (s.mult i) (s.gcdSum i) (s.orbit i)

theorem directMerged_eq :
    directMerged o n u =
    u.countMerged (tagsFor n) (indices k) (planSize n) (marks n) (fun i => o i.val) := by
  simp only [directMerged,Target.countMerged,readAll,Selection.read,digit_eq,stretchFactor]

def directFamilies (Z : ℕ) :=
  let merged := directMerged o n u
  let tuples := merged * normalization (tagsFor n) n u.cycles (indices k) / (planSize n).factorial
  tuples * Z / vertexFactor n

theorem directFamilies_eq (Z : ℕ) :
    directFamilies o n u Z = u.recoverFamilies n Z (fun i => o i.val) := by
  unfold directFamilies
  rw [directMerged_eq]
  rfl

end GraphCounts.Decode

namespace GraphCounts.UnaryVerifier
open Decode Decode.Row Finset
open Tableau.Tape.GridClause.Layout.Joint.Source.Certificate
variable {A Q : Type} [Fintype A] [Fintype Q] (V : UnaryVerifier A Q)

def lookup {k : ℕ} (v : Fin k → ℕ) (i : ℕ) := if h : i < k then v ⟨i,h⟩ else 0

noncomputable def direct (n : ℕ) (v : Fin (V.queries n) → ℕ) :=
  let Z := V.factor n
  (∑ b : V.Targets n, directFamilies (lookup v) (sizes b.val) (target b.val) Z) /
    (V.steps n+1).factorial ^ 6

theorem direct_eq (n : ℕ) (v : Fin (V.queries n) → ℕ) :
    V.direct n v = V.decode n v := by
  unfold direct decode recover total Layout.countMenu
  apply congrArg (fun x => x / (V.steps n+1).factorial ^ 6)
  apply sum_congr rfl
  intro b _
  rw [directFamilies_eq]
  apply congrArg ((target b.val).recoverFamilies (sizes b.val) (V.factor n))
  funext q
  have h : q.val < V.queries n := mem_range.mp
    (query_subset V.codec n (V.length n) V.start V.accept V.rule (V.steps n)
      (mem_biUnion.mpr ⟨b,mem_univ _,q.property⟩))
  rw [lookup,dif_pos h]
  rfl

theorem direct_correct (n : ℕ) (v : Fin (V.queries n) → ℕ) (hv : ∀ i, v i = a i.val) :
    V.direct n v = V.witnesses n :=
  (V.direct_eq n v).trans (V.decode_correct n v hv)

end GraphCounts.UnaryVerifier
