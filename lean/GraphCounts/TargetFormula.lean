import GraphCounts.MergeFormula

/-! Uniform bounds for all targets. A supplied common factor costs nothing
to generate here. Its construction is charged once outside the sum. -/
namespace GraphCounts.Register.Formula
open Arithmetic Mark.Joint Decode Decode.Row
variable {k : ℕ}

def family (n : Fin k → ℕ) (u : Target k) (Z : ℕ) :=
  let a := buildMerge n u
  let b := normal n u Z
  (a.1.seq b.emit,a.2+b.fee)

def targets (test : (Fin k → ℕ) → Target k → Bool) (r Z : ℕ) :=
  Code.buildSum (fun b : Accepted test r => family (sizes b.val) (target b.val) Z)
    (Enumeration.accepted test r).data

theorem targets_eq (test : (Fin k → ℕ) → Target k → Bool) (r Z : ℕ) :
    (targets test r Z).1 = Code.targetsCode test r Z := by
  apply Code.buildSum_eq
  intro b
  simp only [family,buildMerge_eq,normal_code,Code.familyCode]

def normalCap (k r : ℕ) := r + poolSize k (k*r)

theorem normalCap_poly (k : ℕ) : NatPolynomial (normalCap k) :=
  NatPolynomial.var.add ((planSize_poly k).comp ((NatPolynomial.const k).mul .var))

theorem normal_fee (k : ℕ) :
    ∃ Q, NatPolynomial Q ∧ ∀ {r : ℕ} (b : Box k r) (Z : ℕ),
      (normal (sizes b) (target b) Z).fee ≤ Q r := by
  obtain ⟨P,hP,g⟩ := normalize_control k
  refine ⟨_,hP.comp (normalCap_poly k),?_⟩
  intro r b Z
  let s := sizes b
  let u := target b
  let R := normalCap k r
  have a : r ≤ R := Nat.le_add_right _ _
  have z : poolSize k (totalSize s) ≤ R :=
    (poly_mono (planSize_poly k) (Layout.box_size b)).trans (Nat.le_add_left _ _)
  have hn (i) : s i ≤ R := (Nat.le_of_lt_succ (b.val.1 i).isLt).trans a
  have hc (i) : u.cycles i ≤ R := (Nat.le_of_lt_succ (b.val.2.1 i).isLt).trans a
  have hp (i : Fin k) : groupScale (tagsFor s) i ≤ R :=
    (groupScale_le s i).trans ((Nat.le_add_left _ _).trans z)
  have hm : planSize s ≤ R := (planSize_le s).trans ((Nat.le_add_right _ _).trans z)
  have e : (normal s u Z).fee = (normal s u 0).fee := rfl
  rw [e]
  exact (fee_le (fun _ => 0) (normal s u 0)).trans
    (g ⟨R,s,u.cycles,_,planSize s,0,0,hn,hc,hp,hm,Nat.zero_le _,Nat.zero_le _⟩).2

theorem targets_bound (k : ℕ) :
    ∃ P, NatPolynomial P ∧ ∀ (test : (Fin k → ℕ) → Target k → Bool) (r Z : ℕ),
      (targets test r Z).2 ≤ P r := by
  obtain ⟨P,hP,g⟩ := buildMerge_bound k
  obtain ⟨Q,hQ,w⟩ := normal_fee k
  have s := hP.comp ((NatPolynomial.const k).mul .var)
  refine ⟨_,(box_poly k).mul (s.add hQ),?_⟩
  intro test r Z
  apply Code.buildSum_bound
  · rw [Enumeration.length]
    exact accepted_card test r
  intro b _
  exact Nat.add_le_add ((g _ _).trans (poly_mono hP (Layout.box_size b.val))) (w b.val Z)

end GraphCounts.Register.Formula
