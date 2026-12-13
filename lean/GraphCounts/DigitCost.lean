import GraphCounts.JointCost

/-! Arithmetic of dilation reversal at a histogram cell. -/
namespace GraphCounts.Arithmetic
open Mark.Joint Scalar Decode

def digitRun (n c t f i z : ℕ) : Scalar :=
  let num := bin .mul (lit z) (bin .mul (fact (lit n)) (power (lit t) (lit c)))
  let e := bin .mul (bin .div (lit t) (lit 2))
    (bin .sub (bin .mul (lit 2) (lit c)) (lit f))
  let den := bin .mul (fact (bin .mul (lit t) (lit n))) (Scalar.shift e)
  let radix := Scalar.shift (lit t)
  bin .mod (bin .div (bin .div num den) (power radix (lit i))) radix

structure DigitInput where
  n : ℕ
  c : ℕ
  f : ℕ
  i : ℕ
  z : ℕ
  hc : c ≤ n
  hf : f ≤ 2*n
  hi : i ≤ n.choose 2
  hz : z ≤ 2^(2*((stretchFactor n*n)*(stretchFactor n*n)))

theorem digit_control : Controlled (fun a : DigitInput => digitLimit a.n)
    (fun a => digitRun a.n a.c (stretchFactor a.n) a.f a.i a.z) := by
  let r (a : DigitInput) := digitLimit a.n
  have n := tiny fun a : DigitInput => (limits a.n).1
  have c := tiny fun a : DigitInput => a.hc.trans (limits a.n).1
  have t := tiny fun a : DigitInput => (limits a.n).2.1
  have f := tiny fun a : DigitInput => a.hf.trans (limits a.n).2.2.2.2
  have i := tiny fun a : DigitInput => a.hi.trans (limits a.n).2.2.2.1
  have z : Controlled r (fun a => lit a.z) := by
    apply input ((NatPolynomial.const 2).mul (NatPolynomial.var.mul .var))
    intro a
    have h := (limits a.n).2.2.1
    exact a.hz.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 2
      (Nat.mul_le_mul h h)))
  have two : Tiny r (fun _ => lit 2) := ⟨constant 2,_,.const 2,fun _ => le_rfl⟩
  have num := z.bin (n.fact.bin (t.pow c) .mul) .mul
  have e := t.half.mul ((two.mul c).sub f)
  have den := (t.mul n).fact.bin e.shift .mul
  exact ((num.bin den .div).bin (t.shift.power i.ctrl i.small) .div).bin t.shift .mod

theorem digit_budget :
    ∃ P, NatPolynomial P ∧ ∀ a : DigitInput,
      cost (digitRun a.n a.c (stretchFactor a.n) a.f a.i a.z).log ≤ P a.n := by
  obtain ⟨P,hP,b⟩ := digit_control
  have v := NatPolynomial.var
  have t : NatPolynomial digitLimit :=
    ((((NatPolynomial.const 2).mul v).mul v).add (.const 1)).mul (v.add (.const 1))
  exact ⟨_,hP.comp t,fun a => (b a).2⟩

def cellRun (o : ℕ → ℕ) (n c t : ℕ) (L : List ℕ) (m f : ℕ → ℕ) (i : ℕ) :=
  let z := jointRun o (dilate t L) (t*n) c (multAt t m) (sumAt t f)
  let y := digitRun n c t (f 2) i z.1
  (y.val,z.2 + cost y.log)

theorem cell_out (o : ℕ → ℕ) (n c t : ℕ) (L : List ℕ) (m f : ℕ → ℕ) (i : ℕ) :
    (cellRun o n c t L m f i).1 = directDigit o n c t L m f i := by
  simp only [cellRun,joint_out,directDigit,measured_eq]
  rfl

end GraphCounts.Arithmetic
