import GraphCounts.BitProfile

/-! Explicit charges for numerical predicates during program generation.
An integer comparison pays the same operand-sensitive fee as subtraction.
Conjunction pays for both sides, even when evaluation can short-circuit. -/
namespace GraphCounts.Arithmetic
open Mark.Joint

structure Check where
  ok : Bool
  fee : ℕ

namespace Check

def both (a b : Check) : Check := ⟨a.ok && b.ok,a.fee+b.fee+1⟩

def test (p : ℕ → ℕ → Bool) (x y : Scalar) : Check :=
  ⟨p x.val y.val,cost x.log + cost y.log + (Event.mk .sub x.val y.val).cost⟩

def eq := test (fun x y => decide (x = y))
def le := test (fun x y => decide (x ≤ y))
def lt := test (fun x y => decide (x < y))

def all {α : Type} (f : α → Check) : List α → Check
  | [] => ⟨true,1⟩
  | a::l => both (f a) (all f l)

theorem all_ok {α : Type} (f : α → Check) (l : List α) :
    (all f l).ok = true ↔ ∀ a ∈ l, (f a).ok = true := by
  induction l with
  | nil => simp [all]
  | cons a l ih => simp [all,both,ih]

variable {ι : Type} {R : ι → ℕ} {a b : ι → Check}
def Bounded (R : ι → ℕ) (a : ι → Check) :=
  ∃ P, NatPolynomial P ∧ ∀ i, (a i).fee ≤ P (R i)

theorem Bounded.both (ha : Bounded R a) (hb : Bounded R b) :
    Bounded R (fun i => Check.both (a i) (b i)) := by
  obtain ⟨P,hP,x⟩ := ha
  obtain ⟨Q,hQ,y⟩ := hb
  exact ⟨_,(hP.add hQ).add (.const 1),fun i => Nat.add_le_add_right
    (Nat.add_le_add (x i) (y i)) 1⟩

theorem test_bound {x y : ι → Scalar} (p : ℕ → ℕ → Bool)
    (a : Scalar.Controlled R x) (b : Scalar.Controlled R y) :
    Bounded R (fun i => test p (x i) (y i)) := by
  obtain ⟨P,hP,h⟩ := a.bin b .sub
  refine ⟨P,hP,fun i => ?_⟩
  have u := (h i).2
  simp only [test,Scalar.bin,cost,List.map_cons,List.sum_cons,List.map_append,List.sum_append] at u ⊢
  omega

theorem all_bound {α : Type} {f : ι → α → Check}
    (h : ∀ x, Bounded R (fun i => f i x)) (l : List α) :
    Bounded R (fun i => all (f i) l) := by
  induction l with
  | nil => exact ⟨_,.const 1,fun _ => le_rfl⟩
  | cons x l ih => exact (h x).both ih

theorem all_fee {α : Type} {f : α → Check} {B : ℕ} (l : List α)
    (h : ∀ x ∈ l, (f x).fee ≤ B) : (all f l).fee ≤ 1 + l.length*(B+1) := by
  induction l with
  | nil => simp [all]
  | cons x l ih =>
    obtain ⟨u,v⟩ := List.forall_mem_cons.mp h
    have := ih v
    simp only [all,both,List.length_cons,Nat.succ_mul]
    omega

end Check

def fixedSum {α : Type} (f : α → Scalar) : List α → Scalar
  | [] => Scalar.lit 0
  | i::is => Scalar.bin .add (f i) (fixedSum f is)

theorem fixedSum_val {α : Type} (f : α → Scalar) (l : List α) :
    (fixedSum f l).val = (l.map fun x => (f x).val).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [fixedSum,Scalar.bin,Event.out,Op.eval,List.map_cons,List.sum_cons,ih]

theorem fixedSum_bound {α ι : Type} {R : ι → ℕ} {f : ι → α → Scalar}
    (h : ∀ x, Scalar.Controlled R (fun i => f i x)) (l : List α) :
    Scalar.Controlled R (fun i => fixedSum (f i) l) := by
  induction l with
  | nil => exact Scalar.constant 0
  | cons x l ih => exact (h x).bin ih .add

end GraphCounts.Arithmetic
