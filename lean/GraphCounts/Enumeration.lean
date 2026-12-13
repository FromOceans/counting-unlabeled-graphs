import GraphCounts.NumericalProfile
import Mathlib.Data.List.Pi

/-! Explicit finite lists for rectangular scans. Dependent products build
the tail table once at each level, including for empty domains. -/
namespace GraphCounts

structure Enumeration (α : Type) where
  data : List α
  unique : data.Nodup
  complete : ∀ a, a ∈ data

namespace Enumeration
variable {α β : Type}

def fin (k : ℕ) : Enumeration (Fin k) :=
  ⟨List.finRange k,List.nodup_finRange k,by simp⟩

def prod (a : Enumeration α) (b : Enumeration β) : Enumeration (α × β) :=
  ⟨a.data.product b.data,a.unique.product b.unique,fun _ =>
    List.mem_product.mpr ⟨a.complete _,b.complete _⟩⟩

theorem as_set [DecidableEq α] (a : Enumeration α) [Fintype α] :
    a.data.toFinset = Finset.univ := by
  ext x
  simp [a.complete]

theorem length (a : Enumeration α) [Fintype α] : a.data.length = Fintype.card α := by
  classical
  rw [← List.toFinset_card_of_nodup a.unique,a.as_set,Finset.card_univ]

theorem sum (a : Enumeration α) [Fintype α] (f : α → ℕ) :
    (a.data.map f).sum = ∑ i, f i := by
  classical
  rw [← List.sum_toFinset _ a.unique,a.as_set]

variable [DecidableEq α] {F : α → Type}

def tables (f : ∀ i, List (F i)) : (l : List α) → List (∀ i ∈ l, F i)
  | [] => [List.Pi.nil F]
  | i::l =>
    let t := tables f l
    (f i).flatMap fun x => t.map (List.Pi.cons i l x)

theorem tables_eq (f : ∀ i, List (F i)) (l : List α) :
    tables f l = List.pi l f := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [tables,ih,List.pi_cons]

def pi (a : Enumeration α) (f : ∀ i, Enumeration (F i)) : Enumeration (∀ i, F i) where
  data := (tables (fun i => (f i).data) a.data).map (fun g i => g i (a.complete i))
  unique := by
    apply List.Nodup.map
    · intro x y h
      funext i _
      exact congrFun h i
    · rw [tables_eq,← Multiset.coe_nodup,← Multiset.pi_coe]
      exact Multiset.Nodup.pi (Multiset.coe_nodup.mpr a.unique)
        (fun i _ => Multiset.coe_nodup.mpr (f i).unique)
  complete := by
    intro x
    apply List.mem_map.mpr
    refine ⟨fun i _ => x i,?_,rfl⟩
    rw [tables_eq,List.mem_pi]
    exact fun i _ => (f i).complete _

end Enumeration
end GraphCounts
