import GraphCounts.PreparedMerge

/-! Sum joint preparation charges before prefix rewiring. The bound is
uniform over target tests and normalization factors. -/
namespace GraphCounts.Register.Code
open Arithmetic Mark.Joint Decode Decode.Row
variable {k : ℕ}

def buildFamily (n : Fin k → ℕ) (u : Target k) (Z : ℕ) :=
  let q := buildMerge n u
  (q.1.seq (normalizeCode n u Z),q.2)

def buildTargets (test : (Fin k → ℕ) → Target k → Bool) (r Z : ℕ) :=
  buildSum (fun b : Accepted test r => buildFamily (sizes b.val) (target b.val) Z)
    (Enumeration.accepted test r).data

theorem buildTargets_eq (test : (Fin k → ℕ) → Target k → Bool) (r Z : ℕ) :
    (buildTargets test r Z).1 = targetsCode test r Z := by
  apply buildSum_eq
  intro b
  simp only [buildFamily,buildMerge_eq,familyCode]

theorem buildTargets_bound (k : ℕ) :
    ∃ P, NatPolynomial P ∧ ∀ (test : (Fin k → ℕ) → Target k → Bool) (r Z : ℕ),
      (buildTargets test r Z).2 ≤ P r := by
  obtain ⟨P,hP,g⟩ := buildMerge_bound k
  refine ⟨_,(box_poly k).mul (hP.comp ((NatPolynomial.const k).mul .var)),?_⟩
  intro test r Z
  apply buildSum_bound
  · rw [Enumeration.length]
    exact accepted_card test r
  intro b _
  exact (g _ _).trans (poly_mono hP (Layout.box_size b.val))

end GraphCounts.Register.Code
