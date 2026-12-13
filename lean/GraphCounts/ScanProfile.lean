import GraphCounts.ScanWork

/-! Count building and visiting candidate lists, rebuilding the histogram
for each cycle count. Each visit counts once, apart from its predicate. -/
namespace GraphCounts.Enumeration
open Decode Decode.Row Mark.Joint
variable {k : ℕ}

def visits (s : Fin k → ℕ) :=
  let n := planSize s
  let b := buildCells (marks s) n
  2*(n+1) + (n+1)*(b.work + b.out.data.length)

def visitCap (k r : ℕ) :=
  let R := poolSize k r
  2*(R+1) + (R+1)*(cellWork (2*k+2) R + cellWork (2*k+2) R)

theorem visits_poly (k : ℕ) : NatPolynomial (visitCap k) := by
  have s := planSize_poly k
  have n := s.add (.const 1)
  have w := (cell_work_poly (2*k+2)).comp s
  exact ((NatPolynomial.const 2).mul n).add (n.mul (w.add w))

theorem visits_le (s : Fin k → ℕ) : visits s ≤ visitCap k (totalSize s) := by
  have hn : planSize s ≤ poolSize k (totalSize s) :=
    (planSize_le s).trans (Nat.le_add_right _ _)
  have b := cell_work_fit hn (planMarks_length k (tagsFor s))
    (fun i hi => (planMarks_le s i hi).trans (Nat.le_add_left _ _))
  have h := Nat.add_le_add_right hn 1
  exact Nat.add_le_add (Nat.mul_le_mul_left _ h)
    (Nat.mul_le_mul h (Nat.add_le_add b.2.2 b.2.1))

end GraphCounts.Enumeration

namespace GraphCounts.UnaryVerifier
open Enumeration Decode Decode.Row Mark.Joint
open Tableau.Tape.GridClause.Layout.Joint.Source.Certificate
variable {A Q : Type} [Fintype A] [Fintype Q] (V : UnaryVerifier A Q)

noncomputable def listCharge (n : ℕ) :=
  let b := buildBoxes V.groups (V.groupCap n)
  b.work + b.out.data.length + ∑ x : V.Targets n, visits (sizes x.val)

noncomputable def listCap (n : ℕ) :=
  2*boxWork V.groups (V.groupCap n) +
    V.candidates n * visitCap V.groups (V.groups * V.groupCap n)

theorem list_poly : NatPolynomial V.listCap :=
  ((NatPolynomial.const 2).mul ((box_work_poly _).comp V.groupCap_poly)).add
    (V.candidates_poly.mul ((visits_poly _).comp ((NatPolynomial.const _).mul V.groupCap_poly)))

theorem list_le (n : ℕ) : V.listCharge n ≤ V.listCap n := by
  have b := box_work_fit V.groups (V.groupCap n)
  apply Nat.add_le_add
  · rw [two_mul]
    exact Nat.add_le_add b.2.2 b.2.1
  · have each (x : V.Targets n) (_ : x ∈ Finset.univ) :
        visits (sizes x.val) ≤ visitCap V.groups (V.groups * V.groupCap n) :=
      (visits_le _).trans (poly_mono (visits_poly _) (Layout.box_size x.val))
    apply (Finset.sum_le_sum each).trans
    rw [Finset.sum_const,Finset.card_univ,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (terms_le V.codec n (V.length n) V.start V.accept V.rule V.steps)

theorem list_profile :
    ∃ (D : FiniteDecoder) (P : ℕ → ℕ), D.width.eval = V.queries ∧ NatPolynomial P ∧
      ∀ n (v : Fin (V.queries n) → ℕ), (∀ i, v i = a i.val) →
        D.runLists n (Array.ofFn v) = V.witnesses n ∧
        (V.numerical n v).2 + V.listCharge n + V.used n v ≤ P n := by
  obtain ⟨D,hd,g⟩ := V.finite_decoder
  obtain ⟨P,hP,_,z⟩ := V.numerical_profile
  refine ⟨D,_,hd,(hP.add V.list_poly).add V.resources_poly,?_⟩
  intro n v hv
  refine ⟨?_,Nat.add_le_add (Nat.add_le_add (z n v hv).2 (V.list_le n)) (V.used_le n v)⟩
  rw [FiniteDecoder.runLists_eq]
  apply g
  rw [hd]
  intro i hi
  simp [hi,hv]

end GraphCounts.UnaryVerifier
