import GraphCounts.UnaryCounting

/-! A bit-sensitive charge for elementary nonnegative integer arithmetic.
The model assigns a quadratic charge in operand lengths to each operation.
This is an explicit cost convention, not a theorem about the Lean runtime. -/
namespace GraphCounts.Arithmetic
open Finset Mark.Joint

inductive Op | add | sub | mul | div | mod
  deriving Repr, DecidableEq

def Op.eval : Op → ℕ → ℕ → ℕ
  | .add, x,y => x+y
  | .sub, x,y => x-y
  | .mul, x,y => x*y
  | .div, x,y => x/y
  | .mod, x,y => x%y

structure Event where
  op : Op
  x : ℕ
  y : ℕ
  deriving Repr

def Event.out (e : Event) := e.op.eval e.x e.y
def Event.cost (e : Event) := (1+e.x.size+e.y.size)^2

def cost (l : List Event) := (l.map Event.cost).sum
def Fits (b : ℕ) (l : List Event) := ∀ e ∈ l, e.x ≤ 2^b ∧ e.y ≤ 2^b

def charge (b : ℕ) := (1+(b+1)+(b+1))^2

theorem charge_poly : NatPolynomial charge := by
  have v := NatPolynomial.var.add (.const 1)
  exact (((NatPolynomial.const 1).add v).add v).square

theorem bits {x b : ℕ} (h : x ≤ 2^b) : x.size ≤ b+1 :=
  Nat.size_le.mpr (lt_of_le_of_lt h (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)))

theorem cost_le {l : List Event} {b : ℕ} (h : Fits b l) :
    cost l ≤ l.length * charge b := by
  induction l with
  | nil => simp [cost]
  | cons e l ih =>
    have he := h e (by simp)
    have a : e.cost ≤ charge b := Nat.pow_le_pow_left
      (Nat.add_le_add (Nat.add_le_add_left (bits he.1) _) (bits he.2)) _
    have z := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add a z

theorem Fits.mono {l : List Event} {b d : ℕ} (h : Fits b l) (le : b ≤ d) : Fits d l := by
  have e := Nat.pow_le_pow_right (by decide : 0 < 2) le
  exact fun x hx => ⟨(h x hx).1.trans e,(h x hx).2.trans e⟩

theorem fits_append (b : ℕ) (l r : List Event) :
    Fits b (l++r) ↔ Fits b l ∧ Fits b r := by
  simp only [Fits,List.forall_mem_append]

def productTrace (x : ℕ → ℕ) : ℕ → ℕ × List Event
  | 0 => (1,[])
  | i+1 =>
    let p := productTrace x i
    let e : Event := ⟨.mul,p.1,x i⟩
    (e.out,e::p.2)

theorem product_out (x : ℕ → ℕ) (n : ℕ) :
    (productTrace x n).1 = ∏ i ∈ range n, x i := by
  induction n with
  | zero => simp [productTrace]
  | succ n h => simp only [productTrace,Event.out,Op.eval,h,prod_range_succ]

theorem product_length (x : ℕ → ℕ) (n : ℕ) :
    (productTrace x n).2.length = n := by
  induction n with
  | zero => rfl
  | succ n h => simp only [productTrace,List.length_cons,h]

theorem product_fits {x : ℕ → ℕ} {n b : ℕ} (h : ∀ i < n, x i ≤ 2^b) :
    Fits (b*n) (productTrace x n).2 := by
  induction n with
  | zero => simp [Fits,productTrace]
  | succ n ih =>
    have hs := fun i (hi : i < n) => h i (Nat.lt_succ_of_lt hi)
    rw [productTrace]
    simp only [Fits,List.forall_mem_cons]
    rw [Nat.mul_succ]
    refine ⟨⟨?_,(h n (Nat.lt_succ_self n)).trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))⟩,
      (ih hs).mono (Nat.le_add_right _ _)⟩
    rw [product_out]
    have p := Decode.product_bound (range n) x (fun i hi => hs i (mem_range.mp hi))
    rw [card_range] at p
    exact p.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))

def factorialTrace := productTrace (fun i => i+1)
def powerTrace (x : ℕ) := productTrace (fun _ => x)

theorem factorial_out (n : ℕ) : (factorialTrace n).1 = n.factorial := by
  rw [factorialTrace,product_out]
  exact Finset.prod_range_add_one_eq_factorial n

theorem power_out (x n : ℕ) : (powerTrace x n).1 = x^n := by
  rw [powerTrace,product_out,prod_const,card_range]

theorem factorial_fits {n r : ℕ} (hn : n ≤ r) : Fits (r*r) (factorialTrace n).2 :=
  (product_fits (n := n) (b := r) (x := fun i => i+1)
    (fun i hi => (show i+1 ≤ r from le_trans hi hn).trans Nat.lt_two_pow_self.le)).mono
    (Nat.mul_le_mul_left _ hn)

end GraphCounts.Arithmetic
