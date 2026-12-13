import GraphCounts.SetupProfile

/-! A finite expression language for the fixed part of target filtering.
Only slot values vary with the input length. -/
namespace GraphCounts.Filter
open Arithmetic Mark.Joint

inductive Expr (α : Type)
  | lit (n : ℕ)
  | slot (i : α)
  | bin (op : Op) (a b : Expr α)

inductive Test (α : Type)
  | yes
  | eq (a b : Expr α)
  | le (a b : Expr α)
  | lt (a b : Expr α)
  | both (a b : Test α)

variable {α β ι : Type}

def Expr.run (v : α → ℕ) : Expr α → Scalar
  | .lit n => Scalar.lit n
  | .slot i => Scalar.lit (v i)
  | .bin op a b => Scalar.bin op (a.run v) (b.run v)

def Test.run (v : α → ℕ) : Test α → Check
  | .yes => ⟨true,1⟩
  | .eq a b => Check.eq (a.run v) (b.run v)
  | .le a b => Check.le (a.run v) (b.run v)
  | .lt a b => Check.lt (a.run v) (b.run v)
  | .both a b => (a.run v).both (b.run v)

variable {R : ι → ℕ} {v : ι → α → ℕ}

def Bounded (R : ι → ℕ) (v : ι → α → ℕ) :=
  ∀ j, Scalar.Controlled R (fun i => Scalar.lit (v i j))

theorem Expr.bound (h : Bounded R v) (e : Expr α) :
    Scalar.Controlled R (fun i => e.run (v i)) := by
  induction e with
  | lit n => exact Scalar.constant n
  | slot j => exact h j
  | bin op a b x y => exact x.bin y op

theorem Test.bound (h : Bounded R v) (t : Test α) :
    Check.Bounded R (fun i => t.run (v i)) := by
  induction t with
  | yes => exact ⟨_,.const 1,fun _ => le_rfl⟩
  | eq a b => exact Check.test_bound (fun x y => decide (x = y)) (a.bound h) (b.bound h)
  | le a b => exact Check.test_bound (fun x y => decide (x ≤ y)) (a.bound h) (b.bound h)
  | lt a b => exact Check.test_bound (fun x y => decide (x < y)) (a.bound h) (b.bound h)
  | both _ _ a b => exact a.both b

def Test.all (f : β → Test α) : List β → Test α
  | [] => .yes
  | x::xs => .both (f x) (all f xs)

def Expr.sum (f : β → Expr α) : List β → Expr α
  | [] => .lit 0
  | x::xs => .bin .add (f x) (sum f xs)

def Expr.prod (f : β → Expr α) : List β → Expr α
  | [] => .lit 1
  | x::xs => .bin .mul (f x) (prod f xs)

theorem Test.all_ok (v : α → ℕ) (f : β → Test α) (l : List β) :
    ((all f l).run v).ok = true ↔ ∀ i ∈ l, ((f i).run v).ok = true := by
  induction l with
  | nil => simp [all,run]
  | cons x l ih => simp only [all,run,Check.both,Bool.and_eq_true,ih,List.forall_mem_cons]

theorem Expr.sum_val (v : α → ℕ) (f : β → Expr α) (l : List β) :
    ((sum f l).run v).val = (l.map fun i => ((f i).run v).val).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [sum,run,Scalar.bin,Event.out,Op.eval,List.map_cons,List.sum_cons,ih]

theorem Expr.prod_val (v : α → ℕ) (f : β → Expr α) (l : List β) :
    ((prod f l).run v).val = (l.map fun i => ((f i).run v).val).prod := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [prod,run,Scalar.bin,Event.out,Op.eval,List.map_cons,List.prod_cons,ih]

end GraphCounts.Filter
