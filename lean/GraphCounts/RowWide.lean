import GraphCounts.RowOutput

/-! Complete multiplication, division and remainder routines. The bound
includes input normalization, output selection and cleanup. -/
namespace GraphCounts.While.Row
open Multi Binary

def wide (d k : Bool) : Prog := .seq prepare (.seq (compute d) (finish k))

def wideTime (d k : Bool) (x y : Word) :=
  let z := pairResult d x (trim y)
  1+(4*y.length+3)+(1+computeTime d x (trim y)+finishTime k (trim y) z.2 z.1)

def wideOp (d k : Bool) : Arithmetic.Op :=
  if d then (if k then .div else .mod) else .mul

theorem wide_exec (d k : Bool) (hk : k = true → d = true) (x y : Word) :
    Exec (wide d k) (start x y)
      (output ((wideOp d k).eval (value x) (value y)).bits) (wideTime d k x y) := by
  let z := pairResult d x (trim y)
  have h := Exec.seq (prepare_exec x y)
    (Exec.seq (compute_exec d x (trim y)) (finish_exec k (trim y) z.2 z.1))
  have e : trim (selectWord k z.2 z.1) = ((wideOp d k).eval (value x) (value y)).bits := by
    unfold z
    rw [pairResult_eq,trim_eq]
    cases d <;> cases k <;> simp [wideOp,selectWord,Arithmetic.Op.eval,times_val,
      (divide_val x (trim y)).1,(divide_val x (trim y)).2,trim_value] at hk ⊢
  rw [e] at h
  exact h

theorem wideTime_le (d k : Bool) (x y : Word) :
    wideTime d k x y ≤ 12*(width x y)^2 := by
  have a := finishTime_le k d x (trim y)
  have b := ticks_le d x (trim y)
  have c : computeTime d x (trim y) ≤ 2*x.length+x.length*(8*width x (trim y))+4 := by
    unfold computeTime
    split <;> omega
  have l := trim_le y
  have m : width x (trim y) ≤ width x y := by unfold width; omega
  have p := Nat.mul_le_mul_left x.length (Nat.mul_le_mul_left 8 m)
  have u : wideTime d k x y ≤ 12+10*x.length+8*y.length+x.length*(8*width x y) := by
    simp only [wideTime]
    omega
  apply u.trans
  unfold width
  nlinarith

end GraphCounts.While.Row
