import GraphCounts.Compile

/-! Polynomial-size arithmetic straight-line postprocessing. This concerns
the generated programs and their execution on the true prefix. It does not
bound the time to generate a program from the length. -/
namespace GraphCounts.FiniteDecoder
open Register Register.Code Mark.Joint

noncomputable def answers (D : FiniteDecoder) (n : ℕ) : Fin (D.width.eval n) → ℕ :=
  fun i => a i.val

def Profile (D : FiniteDecoder) (f P : ℕ → ℕ) :=
  ∀ n, let p := D.compile n
       let v := D.answers n
       p.out v = f n ∧ p.costAt v ≤ P n

theorem profile_bounds {D : FiniteDecoder} {f P : ℕ → ℕ} (h : D.Profile f P) (n : ℕ) :
    let p := D.compile n
    let l := (p.run (D.answers n)).2
    p.gates ≤ P n ∧ Binary.traffic l + (l.map Binary.eventWork).sum ≤ 13*P n := by
  intro p l
  have b : Arithmetic.cost l ≤ P n := (h n).2
  have := Binary.traffic_le l
  have := Binary.trace_le l
  exact ⟨(p.gates_le (D.answers n)).trans b,by omega⟩

end GraphCounts.FiniteDecoder

namespace GraphCounts.UnaryVerifier
open Register Register.Code Mark.Joint
variable {A Q : Type} [Fintype A] [Fintype Q] (V : UnaryVerifier A Q)

theorem straight_line :
    ∃ (D : FiniteDecoder) (P : ℕ → ℕ), D.width.eval = V.queries ∧
      NatPolynomial P ∧ D.Profile V.witnesses P := by
  obtain ⟨P,hP,g⟩ := V.core_profile
  obtain ⟨w,hw⟩ := LengthExpr.represent V.queries_poly
  obtain ⟨q,hq⟩ := LengthExpr.represent V.length_poly
  obtain ⟨d,hd⟩ := LengthExpr.represent V.steps_poly
  let D : FiniteDecoder := ⟨_,_,V.programData,q,d,w⟩
  refine ⟨D,P,hw,hP,?_⟩
  intro n
  let p := core V.programData n (q.eval n) (d.eval n)
  change (prefixCode (w.eval n) p).out (fun i => a i.val) = V.witnesses n ∧
    (prefixCode (w.eval n) p).costAt (fun i => a i.val) ≤ P n
  unfold out costAt
  rw [prefix_run,hw]
  unfold p
  rw [hq,hd]
  exact g n (fun i => a i.val) (fun _ => rfl)

end GraphCounts.UnaryVerifier

namespace GraphCounts
open Mark.Joint

theorem unary_counting_straight_line {f : ℕ → ℕ} (h : UnaryCounting f) :
    ∃ (D : FiniteDecoder) (P : ℕ → ℕ), NatPolynomial P ∧ D.Profile f P := by
  obtain ⟨A,Q,_,_,V,rfl⟩ := h
  obtain ⟨D,P,_,hP,hD⟩ := V.straight_line
  exact ⟨D,P,hP,hD⟩

end GraphCounts
