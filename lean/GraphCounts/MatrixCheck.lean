import GraphCounts.CheckCost

/-! Division and remainder tests for all matrix digits. The cell order is
fixed by the verifier, independently of the input length. -/
namespace GraphCounts.Arithmetic
open Scalar Decode Mark.Joint
variable {α ι : Type} {k : ℕ}

def checkDigits (w d : α → Scalar) : List α → Scalar → Check
  | [],_ => ⟨true,1⟩
  | a::l,x => (Check.eq (bin .div x (w a)) (d a)).both
    (checkDigits w d l (bin .mod x (w a)))

theorem checkDigits_ok (w d : α → Scalar) (l : List α) (x : Scalar) :
    (checkDigits w d l x).ok = true ↔
      readWeights (l.map fun i => (w i).val) x.val = l.map (fun i => (d i).val) := by
  induction l generalizing x with
  | nil => simp [checkDigits,readWeights]
  | cons a l ih =>
    simp only [checkDigits,Check.both,Bool.and_eq_true,ih,Check.eq,Check.test,decide_eq_true_eq,
      List.map_cons,readWeights,List.cons.injEq,bin,Event.out,Op.eval]

theorem checkDigits_bound {R : ι → ℕ} {w d : ι → α → Scalar}
    (hw : ∀ a, Controlled R (fun i => w i a)) (hd : ∀ a, Controlled R (fun i => d i a))
    (l : List α) {x : ι → Scalar} (hx : Controlled R x) :
    Check.Bounded R (fun i => checkDigits (w i) (d i) l (x i)) := by
  induction l generalizing x with
  | nil => exact ⟨_,.const 1,fun _ => le_rfl⟩
  | cons a l ih =>
    exact (Check.test_bound (fun x y => decide (x = y)) (hx.bin (hw a) .div) (hd a)).both
      (ih (hx.bin (hw a) .mod))

def matrixDigit (u : Target k) (a : Cell k) :=
  bin .mul (lit (if a.val.1 = a.val.2 then 1 else 2)) (lit (u.matrix a.val.1 a.val.2))

def matrixStart (c e f : ℕ) :=
  bin .add (bin .mul (lit 2) (lit e)) (bin .sub (bin .mul (lit 2) (lit c)) (lit f))

def matrixCheck (u : Target k) (p : ℕ → ℕ) (c e f : ℕ) :=
  checkDigits (fun a => lit (cellWeight p a)) (matrixDigit u)
    (orderCells (triangle (indices k))) (matrixStart c e f)

theorem matrix_ok (u : Target k) (p : ℕ → ℕ) (c e f : ℕ) :
    (matrixCheck u p c e f).ok = true ↔
      readMatrix p (indices k) c e f = (orderCells (triangle (indices k))).map u.digit :=
  checkDigits_ok _ _ _ _

theorem matrix_bound {R : ι → ℕ} {u : ι → Target k} {p : ι → ℕ → ℕ} {c e f : ι → ℕ}
    (hm : ∀ a b i, (u i).matrix a b ≤ R i)
    (hw : ∀ a : Cell k, ∀ i, cellWeight (p i) a ≤ R i)
    (hc : ∀ i, c i ≤ R i) (he : ∀ i, e i ≤ R i) (hf : ∀ i, f i ≤ R i) :
    Check.Bounded R (fun i => matrixCheck (u i) (p i) (c i) (e i) (f i)) := by
  have t := ((constant 2).bin (scalar he) .mul).bin
    (((constant 2).bin (scalar hc) .mul).bin (scalar hf) .sub) .add
  exact checkDigits_bound (w := fun i a => lit (cellWeight (p i) a))
    (d := fun i => matrixDigit (u i)) (fun a => scalar (hw a))
    (fun a => (constant (if a.val.1 = a.val.2 then 1 else 2)).bin
      (scalar (hm a.val.1 a.val.2)) .mul) _ t

end GraphCounts.Arithmetic
