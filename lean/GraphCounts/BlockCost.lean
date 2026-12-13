import GraphCounts.ExponentCost

/-! Traced arithmetic for one marked digit, including the two divisions
before the final residue. -/
namespace GraphCounts.Arithmetic
open Mark.Joint Scalar

def blockRun (N C d S B H h v : ℕ) : Scalar :=
  let a := bin .mul (fact (lit S)) (Scalar.shift (anchor (lit d) (lit B)))
  let b := bin .mul (bin .mul a (power (lit d) (lit C))) (fact (lit C))
  let k := bin .mul b (Scalar.shift (bin .mul (lit H) (lit C)))
  let num := bin .mul k (lit v)
  let den := bin .mul (fact (lit N)) (Scalar.shift (anchor (lit d) (lit C)))
  let radix := Scalar.shift (lit C)
  let offset := power radix (bin .sub (lit H) (lit h))
  bin .mod (bin .div (bin .div num den) offset) radix

theorem block_out (N C d S B H h v : ℕ) :
    (blockRun N C d S B H h v).val =
      Decode.readBlock H h C (Mark.scale C d S B H * v) (Mark.divisor N C d) := rfl

structure BlockInput where
  r : ℕ
  N : ℕ
  C : ℕ
  d : ℕ
  S : ℕ
  B : ℕ
  H : ℕ
  h : ℕ
  v : ℕ
  hn : N ≤ r
  hc : C ≤ r
  hd : d ≤ r
  hs : S ≤ r
  hb : B ≤ r
  hh : H ≤ r
  lo : h ≤ r
  hv : v ≤ 2^(2*(r*r))

theorem block_control : Controlled BlockInput.r
    (fun i => blockRun i.N i.C i.d i.S i.B i.H i.h i.v) := by
  have n := tiny BlockInput.hn
  have c := tiny BlockInput.hc
  have d := tiny BlockInput.hd
  have s := tiny BlockInput.hs
  have b := tiny BlockInput.hb
  have h := tiny BlockInput.hh
  have l := tiny BlockInput.lo
  have v := input ((NatPolynomial.const 2).mul (NatPolynomial.var.mul .var)) BlockInput.hv
  have a := s.fact.bin (d.anchor b).shift .mul
  have t := (a.bin (d.pow c) .mul).bin c.fact .mul
  have k := t.bin (h.mul c).shift .mul
  have den := n.fact.bin (d.anchor c).shift .mul
  have diff := h.sub l
  have off := c.shift.power diff.ctrl diff.small
  exact (((k.bin v .mul).bin den .div).bin off .div).bin c.shift .mod

def blockAt (p : Mark.Plan) (h j v : ℕ) :=
  blockRun (p.N j) (p.C j) p.d p.S p.B p.H h v

theorem block_budget :
    ∃ P, NatPolynomial P ∧ ∀ {p : Mark.Plan} {r h j v : ℕ}, Mark.Fits p r →
      h ≤ r → j ≤ p.B → v ≤ 2^(2*(r*r)) → cost (blockAt p h j v).log ≤ P r := by
  obtain ⟨P,hP,u⟩ := block_control
  refine ⟨P,hP,?_⟩
  intro p r h j v f hh hj hv
  exact (u ⟨r,p.N j,p.C j,p.d,p.S,p.B,p.H,h,v,f.N j hj,f.C j hj,f.d,f.S,
    f.B,f.H,hh,hv⟩).2

end GraphCounts.Arithmetic
