import GraphCounts.AnswerLookup
import GraphCounts.CountingHardness

/-! Two input words, the unary instance and the packed graph answers.
There is no advice or program string. -/
namespace GraphCounts.While.Params
open Mark.Joint Call

structure Supply where
  word : ℕ → Binary.Word
  bound : ℕ → ℕ
  poly : NatPolynomial bound
  fits : ∀ n, (word n).length ≤ bound n

def Supply.ctx (s : Supply) : Params ℕ where
  Var := Bool
  arg n b := if b then s.word n else unary n
  size := id
  cap n := n + s.bound n
  poly := NatPolynomial.var.add s.poly
  bounded n b := by
    cases b
    · simp [unary]
    · exact (s.fits n).trans (Nat.le_add_left _ _)

theorem Supply.preserves (u : Supply) : Preserves root u.ctx id := by
  intro f g
  obtain ⟨I,i,p,src,o,T,hT,e⟩ := g
  let s := fun j => (src j).map (fun _ => false)
  refine ⟨I,i,p,s,o,T,hT,fun n => ?_⟩
  have eq : u.ctx.initial s n = root.initial src n := by
    funext j
    unfold initial s
    cases src j <;> rfl
  rw [eq]
  exact e n

noncomputable def graphSupply {q : ℕ → ℕ} (h : NatPolynomial q) : Supply :=
  ⟨fun n => graphBits (q n),_,h.mul ((NatPolynomial.const 1).add
    ((NatPolynomial.const 2).mul ((h.mul h).add (.const 1)))),fun _ => bits_bound _⟩

noncomputable abbrev supplied {q : ℕ → ℕ} (h : NatPolynomial q) := (graphSupply h).ctx

theorem supplied_preserves {q : ℕ → ℕ} (h : NatPolynomial q) :
    Preserves root (supplied h) id := (graphSupply h).preserves

theorem supplied_reads {q : ℕ → ℕ} (h : NatPolynomial q) :
    (supplied h).Reads (fun n => clipped (q n)) :=
  reads_bits (argument (supplied h) true)

end GraphCounts.While.Params

namespace GraphCounts.UnaryVerifier
open While While.Params Decode Decode.Row Finset
open Tableau.Tape.GridClause.Layout.Joint.Source.Certificate
variable {A Q : Type} [Fintype A] [Fintype Q] (V : UnaryVerifier A Q)

theorem supply_covers (n j : ℕ) (h : j ≤ tupleBound V.groups (V.groups * V.groupCap n)) :
    clipped (V.queries n) j = a j :=
  if_pos (show j < V.queries n from Nat.lt_succ_of_le h)

theorem prefix_reduce {C : Params ℕ} (w : Preserves root C id)
    (o : C.Reads (fun n => clipped (V.queries n))) : C.Large V.witnesses := by
  have chk : C.FilterData (fun n =>
      pass V.codec n (V.length n) V.start V.accept V.rule (V.steps n)) := by
    intro Y E t v s u a b
    exact V.verifier_filter (w.trans v) (n := s) a b
  have e := accepted_with (r := V.groupCap) o
    V.supply_covers (w.small (root_poly V.groupCap_poly)) (w.large V.factor_large) _ chk
  have d := ((root_poly V.steps_poly).succ.fact).pow (Small.const root 6)
  have t : C.Large (fun n =>
      (∑ b : V.Targets n, directFamilies a (sizes b.val) (target b.val) (V.factor n)) /
        (V.steps n+1).factorial ^ 6) := e.div (w.large d)
  simpa only [V.family_sum] using t

theorem supplied_reduce : (supplied V.queries_poly).Large V.witnesses :=
  V.prefix_reduce (supplied_preserves _) (supplied_reads _)

end GraphCounts.UnaryVerifier
