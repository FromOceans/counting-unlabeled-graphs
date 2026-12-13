import GraphCounts.HistogramCost

/-! Accumulate nonnegative outputs, retaining their charges and charging
each addition at its actual operand widths. -/
namespace GraphCounts.Arithmetic
open Finset

def collect : List (ℕ × ℕ) → ℕ × ℕ
  | [] => (0,0)
  | x::xs =>
    let a := collect xs
    let e : Event := ⟨.add,x.1,a.1⟩
    (e.out,x.2 + a.2 + e.cost)

theorem collect_val (xs : List (ℕ × ℕ)) : (collect xs).1 = (xs.map Prod.fst).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [collect,Event.out,Op.eval,List.map_cons,List.sum_cons,ih]

theorem collect_cost {b : ℕ} (xs : List (ℕ × ℕ)) (h : (collect xs).1 ≤ 2^b) :
    (collect xs).2 ≤ (xs.map Prod.snd).sum + xs.length * charge b := by
  induction xs with
  | nil => simp [collect]
  | cons x xs ih =>
    simp only [collect,Event.out,Op.eval] at h
    have a := (Nat.le_add_left _ _).trans h
    have d := (Nat.le_add_right _ _).trans h
    have e : (Event.mk .add x.1 (collect xs).1).cost ≤ charge b :=
      Nat.pow_le_pow_left (Nat.add_le_add (Nat.add_le_add_left (bits d) _) (bits a)) _
    simp only [collect,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    have := ih a
    omega

variable {ι : Type} (s : Finset ι) (f : ι → ℕ × ℕ)

noncomputable def gather := collect (s.toList.map f)

theorem gather_val : (gather s f).1 = ∑ i ∈ s, (f i).1 := by
  rw [gather,collect_val,List.map_map]
  exact Finset.sum_map_toList _ _

theorem gather_cost {b : ℕ} (h : (gather s f).1 ≤ 2^b) :
    (gather s f).2 ≤ (∑ i ∈ s, (f i).2) + s.card * charge b := by
  have z := collect_cost _ h
  rw [List.map_map,List.length_map,Finset.length_toList,Finset.sum_map_toList] at z
  exact z

end GraphCounts.Arithmetic
