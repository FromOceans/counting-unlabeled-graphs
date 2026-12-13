import GraphCounts.ChargedTargets

/-! Bounds for screening and setup depend only on a finite decoder and
its input length. No assumption on acceptance or the oracle is required. -/
namespace GraphCounts.Builder
open Arithmetic Register Decode Decode.Row Decode.Row.Tables Mark.Joint

theorem boxFee_bound (k : ℕ) : FeeBound id (boxFee k) := by
  have a := Enumeration.box_work_poly k
  refine ⟨_,(a.add a).add ((box_poly k).mul (Filter.sym_poly k)),fun r => ?_⟩
  obtain ⟨_,x,y⟩ := Enumeration.box_work_fit k r
  exact Nat.add_le_add (Nat.add_le_add y x) (Filter.sym_bound _ _)

theorem overhead_bound (D : FiniteDecoder) :
    FeeBound id (fun n => overhead D.plan n (D.length.eval n) (D.steps.eval n)) := by
  obtain ⟨A,hA,a⟩ := retained_bound (D.c+(6+6))
  obtain ⟨B,hB,b⟩ := boxFee_bound (D.c+(6+6))
  obtain ⟨C,hC,c⟩ := Filter.all_bound D.plan
  obtain ⟨E,hE,e⟩ := bands_poly 6
  have x := D.steps.poly.add (.const 1)
  have y := (budget_poly 6).comp x
  have z := ((NatPolynomial.var.add D.length.poly).add D.steps.poly).add (.const 1)
  refine ⟨_,((hA.comp y).add ((hB.comp y).add (hC.comp z))).add (hE.comp x),fun n => ?_⟩
  exact Nat.add_le_add (Nat.add_le_add (a _ _) (Nat.add_le_add (b _) (c _ _ _))) (e _)

end GraphCounts.Builder

namespace GraphCounts.FiniteDecoder
open Register Arithmetic Decode.Row

def integrated (D : FiniteDecoder) (n : ℕ) :=
  let m := D.steps.traced n
  let l := D.length.traced n
  let w := D.width.traced n
  let r := Scalar.bin .add m (Scalar.lit 1)
  let f := correctionRun D.plan.T r.val
  let q := Builder.fullTargets D.plan n l.val m.val f.data.val
  let z := Formula.divide r.val
  let b := bindPrefix w.val (q.1.seq (Tree.expr z))
  let e := (cost r.log + cost l.log) + cost w.log
  (b.1,b.2 + (((e + q.2) + z.fee) + (cost f.data.log + f.extra)))

theorem integrated_eq (D : FiniteDecoder) (n : ℕ) :
    D.integrated n = ((D.build n).1,(D.build n).2 +
      Builder.overhead D.plan n (D.length.eval n) (D.steps.eval n)) := by
  have rearrange {α : Type} (x : α) (a b c d e t : ℕ) :
      (x,a + (((b + (c+t)) + d) + e)) = (x,(a + (((b+c)+d)+e)) + t) := by
    congr 1
    omega
  simp only [integrated,Builder.fullTargets_eq,build,Scalar.bin,Scalar.lit,Event.out,
    Op.eval,LengthExpr.traced_val]
  unfold Filter.test Filter.Test.measure
  exact rearrange _ _ _ _ _ _ _

end GraphCounts.FiniteDecoder
