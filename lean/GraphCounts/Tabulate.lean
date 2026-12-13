import GraphCounts.Fanout

/-! Compile a vector of single-result programs to one program with
one output register reference per component. -/
namespace GraphCounts.Register.Code
open Arithmetic Finset
variable {ι : Type}

def tab : (n : ℕ) → (Fin n → Code ι Unit) → Code ι (Fin n)
  | 0,_ => .ret Fin.elim0
  | n+1,f =>
    ((f 0).pair (tab n (fun i => f i.succ))).post
      (Fin.cases (.slot (.inl ())) (fun i => .slot (.inr i)))

theorem tab_val (n : ℕ) (f : Fin n → Code ι Unit) (v : ι → ℕ) :
    ((tab n f).run v).1 = (fun i => (f i).out v) := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    rw [tab,post_run,pair_run]
    simp only [ih]
    funext i
    cases i using Fin.cases <;> rfl

theorem tab_cost (n : ℕ) (f : Fin n → Code ι Unit) (v : ι → ℕ) :
    (tab n f).costAt v = ∑ i, (f i).costAt v := by
  induction n with
  | zero => simp [tab,costAt,run,cost]
  | succ n ih =>
    rw [tab,post,seq_cost,pair_cost,ih,Fin.sum_univ_succ]
    rfl

def lit (n : ℕ) : Code ι Unit := one (.lit n)
def get (i : ι) : Code ι Unit := one (.slot i)

@[simp] theorem lit_out (n : ℕ) (v : ι → ℕ) : (lit n).out v = n := rfl
@[simp] theorem get_out (i : ι) (v : ι → ℕ) : (get i).out v = v i := rfl
@[simp] theorem lit_cost (n : ℕ) (v : ι → ℕ) : (lit n).costAt v = 0 := rfl
@[simp] theorem get_cost (i : ι) (v : ι → ℕ) : (get i).costAt v = 0 := rfl

structure Models (p : Code ι Unit) (v : ι → ℕ) (z : Scalar) : Prop where
  val : p.out v = z.val
  work : p.costAt v ≤ cost z.log

theorem Models.bin {p q : Code ι Unit} {v : ι → ℕ} {a b : Scalar}
    (h : p.Models v a) (g : q.Models v b) (op : Op) :
    (binary op p q).Models v (Scalar.bin op a b) := by
  constructor
  · rw [binary_out,h.val,g.val]; rfl
  · rw [binary_cost,h.val,g.val,add_comm]
    have e := Nat.add_le_add h.work g.work
    rw [← Scalar.cost_append] at e
    exact Nat.add_le_add le_rfl e

theorem constant (v : ι → ℕ) (a : Scalar) : (lit a.val).Models v a :=
  ⟨rfl,Nat.zero_le _⟩

theorem model_input (v : ι → ℕ) (i : ι) : (get i).Models v (Scalar.lit (v i)) :=
  ⟨rfl,le_rfl⟩

end GraphCounts.Register.Code
