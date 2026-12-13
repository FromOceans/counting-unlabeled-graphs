import GraphCounts.BlockCost

/-! Restore the marked weight from a Newton coefficient. -/
namespace GraphCounts.Arithmetic
open Mark.Joint Scalar

def restoreRun (p : Mark.Plan) (b h y : ℕ) : Scalar :=
  let n := lit p.n
  let c := lit p.c
  let d := lit p.d
  let r := bin .sub c (lit b)
  let k := fact (bin .sub n (bin .mul d r))
  let u := anchor d (lit b)
  let z := bin .mul (lit h) (lit b)
  let e := bin .add (bin .sub (anchor d (lit p.B)) u) z
  let t := bin .mul (fact (lit b)) (bin .div (fact (lit p.S)) k)
  let m := bin .mul (bin .mul t (power d (lit b))) (Scalar.shift e)
  let num := bin .mul (bin .mul (fact n) (Scalar.shift (anchor d c))) (bin .div (lit y) m)
  let j := bin .mul k (bin .mul (power d r) (fact r))
  let den := bin .mul j (Scalar.shift (bin .add u (bin .mul (lit h) r)))
  bin .div num den

theorem restore_out (p : Mark.Plan) (v : Fin (p.B+1) → ℕ) (b h : ℕ) :
    (restoreRun p b h (interpolate p.x p.B (p.sample v h) b)).val =
      Mark.refineStep p v b h := rfl

structure RestoreInput where
  p : Mark.Plan
  r : ℕ
  b : ℕ
  h : ℕ
  y : ℕ
  fit : Mark.Fits p r
  hb : b ≤ r
  hh : h ≤ r
  hy : y ≤ 2^r

theorem restore_control : Controlled RestoreInput.r
    (fun i => restoreRun i.p i.b i.h i.y) := by
  have n := tiny (fun i : RestoreInput => i.fit.n)
  have c := tiny (fun i : RestoreInput => i.fit.c)
  have d := tiny (fun i : RestoreInput => i.fit.d)
  have B := tiny (fun i : RestoreInput => i.fit.B)
  have S := tiny (fun i : RestoreInput => i.fit.S)
  have b := tiny RestoreInput.hb
  have h := tiny RestoreInput.hh
  have y := input NatPolynomial.var RestoreInput.hy
  have r := c.sub b
  have k := (n.sub (d.mul r)).fact
  have u := d.anchor b
  have e := ((d.anchor B).sub u).add (h.mul b)
  have t := b.fact.bin (S.fact.bin k .div) .mul
  have m := (t.bin (d.pow b) .mul).bin e.shift .mul
  have num := (n.fact.bin (d.anchor c).shift .mul).bin (y.bin m .div) .mul
  have j := k.bin ((d.pow r).bin r.fact .mul) .mul
  have den := j.bin (u.add (h.mul r)).shift .mul
  exact num.bin den .div

theorem restore_budget :
    ∃ P, NatPolynomial P ∧ ∀ {p : Mark.Plan} {r b h : ℕ} (v : Fin (p.B+1) → ℕ),
      Mark.Fits p r → b ≤ p.B → h ≤ r →
      cost (restoreRun p b h (interpolate p.x p.B (p.sample v h) b)).log ≤ P r := by
  obtain ⟨P,hP,u⟩ := restore_control
  refine ⟨P,hP,?_⟩
  intro p r b h v f hb hh
  exact (u ⟨p,r,b,h,_,f,hb.trans f.B,hh,Newton.coefficients (f.samples v h) b hb⟩).2

end GraphCounts.Arithmetic
