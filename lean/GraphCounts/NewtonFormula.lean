import GraphCounts.SampleFormula

/-! Generate the binomial coefficients used at every Newton degree. -/
namespace GraphCounts.Register.Formula
open Arithmetic
variable {ι : Type} {k : ℕ}

def linear (x : ℕ) (idx : ℕ → ℕ) (row : Fin k → ι) : ℕ → Formula ι
  | 0 => const (Scalar.lit 0)
  | i+1 =>
    let a := if h : i < k then Formula.input (row ⟨i,h⟩) else const (Scalar.lit 0)
    let c := chooseTrace x (idx i)
    op .add (linear x idx row i) (op .mul (const ⟨c.1,c.2⟩) a)

theorem linear_code (x : ℕ) (idx : ℕ → ℕ) (row : Fin k → ι) (m : ℕ) :
    (linear x idx row m).emit = Code.linear x idx row m := by
  induction m with
  | zero => rfl
  | succ i ih =>
    simp only [linear,Code.linear,emit,ih,choose_out]
    split <;> rfl

theorem linear_fee (x : ℕ) (idx f : ℕ → ℕ) (row : Fin k → ι) (m : ℕ) :
    (linear x idx row m).fee ≤ cost (dot x idx f m).2 := by
  induction m with
  | zero => exact le_rfl
  | succ i ih =>
    rw [linear,dot]
    split <;> simp only [fee,Scalar.lit,cost,List.map_append,List.sum_append,
      List.map_cons,List.sum_cons,List.map_nil,List.sum_nil] at * <;> omega

def headRow (x k : ℕ) : Formula (Fin (k+1) ⊕ Fin k) :=
  op .sub (.input (.inl 0)) (linear x Nat.succ Sum.inr k)

def newton (x : ℕ) : (d : ℕ) → Code (Fin (d+1)) (Fin (d+1)) × ℕ
  | 0 => (.ret Src.slot,0)
  | d+1 =>
    let l := newton x d
    let h := headRow x (d+1)
    let b := h.emit.keep.post (Fin.cases (.slot (.inr ())) (fun i => .slot (.inl (.inr i))))
    (((Code.forward (d+1)).seq l.1).keep.seq b,l.2+h.fee)

theorem newton_code (x d : ℕ) : (newton x d).1 = Code.newton x d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [newton,Code.newton,ih,headRow,emit,linear_code,Code.back,Code.headCode]

theorem newton_fee (x d : ℕ) (f : ℕ → ℕ) :
    (newton x d).2 ≤ cost (reconstruct x d f).2 := by
  induction d generalizing f with
  | zero => exact le_rfl
  | succ d ih =>
    let g := cacheRow (d+1) (delta f)
    let r := cacheRow (d+1) (reconstruct x d g).1
    have a := ih g
    have b := linear_fee x Nat.succ r (Sum.inr : Fin (d+1) → Fin (d+2) ⊕ Fin (d+1)) (d+1)
    simp only [newton,headRow,fee,zero_add,reconstruct]
    simp only [g,r,cost,List.map_append,List.sum_append,List.map_cons,List.sum_cons] at a b ⊢
    omega

end GraphCounts.Register.Formula
