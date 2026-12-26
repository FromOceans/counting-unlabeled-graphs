import GraphCounts.ExcessTail

/-! Generate nondecreasing cycle lists with prescribed length, sum
and at most B units outside the distinguished lengths. -/
namespace GraphCounts.BitLayer.Excess
open Finset

def lists : ℕ → ℕ → ℕ → ℕ → Finset (List ℕ)
  | 0,s,_,_ => if s = 0 then {[]} else ∅
  | k+1,s,b,B =>
    ((range (s+1)).filter (fun x => b ≤ x ∧ (k+1)*x ≤ s ∧ off x ≤ B)).biUnion
      (fun x => (lists k (s-x) x (B-off x)).image (List.cons x))

theorem sum_floor {L : List ℕ} {b : ℕ} (u : ∀ x ∈ L, b ≤ x) :
    L.length*b ≤ L.sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    obtain ⟨a,h⟩ := List.forall_mem_cons.mp u
    rw [List.length_cons,Nat.succ_mul,List.sum_cons]
    have := ih h
    omega

theorem mem_lists (k s b B : ℕ) (L : List ℕ) :
    L ∈ lists k s b B ↔ L.length = k ∧ L.sum = s ∧
      (∀ x ∈ L, b ≤ x) ∧ L.Pairwise (· ≤ ·) ∧ waste L ≤ B := by
  induction k generalizing s b B L with
  | zero =>
    cases L <;> by_cases h : s = 0 <;> simp [lists,h,waste,eq_comm]
  | succ k ih =>
    constructor
    · intro v
      rw [lists,mem_biUnion] at v
      obtain ⟨x,g,m⟩ := v
      obtain ⟨f,a,_,c⟩ := mem_filter.mp g
      obtain ⟨R,t,rfl⟩ := mem_image.mp m
      obtain ⟨l,r,h,u,y⟩ := (ih _ _ _ _).mp t
      have := mem_range.mp f
      have w : waste (x::R) = off x+waste R := rfl
      rw [List.length_cons,List.sum_cons,List.pairwise_cons,List.forall_mem_cons,w]
      exact ⟨by omega,by omega,⟨a,fun z hz => a.trans (h z hz)⟩,⟨h,u⟩,by omega⟩
    · cases L with
      | nil => simp
      | cons x R =>
        rw [List.length_cons,List.sum_cons,List.pairwise_cons,List.forall_mem_cons]
        rintro ⟨l,r,⟨a,_⟩,⟨h,u⟩,y⟩
        have w : waste (x::R) = off x+waste R := rfl
        rw [w] at y
        have p := sum_floor h
        rw [lists,mem_biUnion]
        refine ⟨x,mem_filter.mpr ⟨mem_range.mpr (by omega),a,?_,by omega⟩,
          mem_image.mpr ⟨R,(ih _ _ _ _).mpr ⟨by omega,by omega,h,u,by omega⟩,rfl⟩⟩
        rw [Nat.succ_mul,← Nat.succ.inj l]
        omega

end GraphCounts.BitLayer.Excess
