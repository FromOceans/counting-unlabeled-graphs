import GraphCounts.PrefixStats

/-! Charge each occurrence of a prefix query in the fixed test, even
when two occurrences could use a shared table. -/
namespace GraphCounts.Filter
open Arithmetic Decode Decode.Row Decode.Row.Tables Mark.Joint Finset

def Expr.keys {α : Type} : Expr α → List α
  | .lit _ => []
  | .slot i => [i]
  | .bin _ a b => a.keys ++ b.keys

def Test.keys {α : Type} : Test α → List α
  | .yes => []
  | .le a b | .lt a b | .eq a b => a.keys ++ b.keys
  | .both a b => a.keys ++ b.keys

variable {k c t K : ℕ}

def Test.measure (p : T k) (v : Env k) :=
  let z := p.run v.fast
  (z.ok,z.fee + (p.keys.map v.extra).sum)

theorem Test.measure_bound (p : T (c+(K+K))) :
    FeeBound Case.size (fun i : Case c K => (p.measure i.env).2) := by
  obtain ⟨P,hP,g⟩ := p.bound (Case.bounded c K)
  obtain ⟨Q,hQ,h⟩ := fee_list (f := fun i : Case c K => i.env.extra) extra_bound p.keys
  refine ⟨_,hP.add hQ,fun i => ?_⟩
  simp only [measure,Env.fast_eq]
  exact Nat.add_le_add (g i) (h i)

variable [NeZero K] (P : StaticPlan c t K)

def test (n q d : ℕ) (s : Fin (c+(K+K)) → ℕ) (u : Target (c+(K+K))) :=
  ((compile P).measure (environment K n q d s u)).1

theorem test_eq (n q d : ℕ) : test P n q d = P.test n q d := by
  funext s u
  simp only [test,Test.measure,Env.fast_eq,compile_eq]

def fee (n q d : ℕ) (b : Box (c+(K+K)) (groupBudget (d+1) K)) :=
  ((compile P).measure (environment K n q d (sizes b) (target b))).2

theorem fee_bound :
    ∃ Q, NatPolynomial Q ∧ ∀ n q d b, fee P n q d b ≤ Q (n+q+d+1) := by
  obtain ⟨Q,hQ,g⟩ := Test.measure_bound (compile P)
  refine ⟨Q,hQ,?_⟩
  intro n q d b
  exact g ⟨n,q,d,sizes b,target b,
    fun i => Nat.le_of_lt_succ (b.val.1 i).isLt,
    fun i => Nat.le_of_lt_succ (b.val.2.1 i).isLt,
    fun i => Nat.le_of_lt_succ (b.val.2.2.1 i).isLt,
    fun i j => Nat.le_of_lt_succ (b.val.2.2.2 i j).isLt⟩

def allFees (n q d : ℕ) := ∑ b, fee P n q d b

theorem all_bound :
    ∃ Q, NatPolynomial Q ∧ ∀ n q d, allFees P n q d ≤ Q (n+q+d+1) := by
  obtain ⟨Q,hQ,g⟩ := fee_bound P
  have cap := (box_poly (c+(K+K))).comp (budget_poly K)
  refine ⟨_,cap.mul hQ,?_⟩
  intro n q d
  apply (sum_le_sum (fun b _ => g n q d b)).trans
  rw [sum_const,card_univ,smul_eq_mul]
  exact Nat.mul_le_mul_right _ ((box_card _ _).trans
    (poly_mono cap (show d+1 ≤ n+q+d+1 by omega)))

end GraphCounts.Filter
