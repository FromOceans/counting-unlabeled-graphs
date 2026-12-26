import GraphCounts.BulkTransport

/-! The state holds only the remaining size, cycle count, excess allowance
and one gcd sum per length still to be processed. -/
namespace GraphCounts.BitLayer.BulkDP
open Mark Decode Excess Finset
open scoped Classical

theorem terminal (s k B : ℕ) (f : ℕ → ℕ) :
    total [] s k B f = if s = 0 ∧ k = 0 then 1 else 0 := by
  have e : (types s k).filter (allowed [] B) =
      if s = 0 ∧ k = 0 then ({0} : Finset Shape) else ∅ := by
    ext R
    rw [mem_filter,mem_types]
    have u : allowed [] B R → R = 0 := by
      intro v
      exact Multiset.eq_zero_of_forall_notMem (fun x hx => List.not_mem_nil (v.1 x hx))
    split
    · next h =>
      rw [mem_singleton]
      refine ⟨fun g => u g.2,?_⟩
      rintro rfl
      simp [Positive,allowed,field,h.1,h.2]
    · next h =>
      simp only [notMem_empty,iff_false]
      rintro ⟨⟨_,l,c⟩,a⟩
      rw [u a] at l c
      exact h ⟨l.symm,c.symm⟩
  unfold total term
  rw [← sum_filter,e]
  split <;> simp [number,z,energy,field]

def jump (i r : ℕ) (I G : List ℕ) : List ℕ :=
  List.zipWith (fun j x => x+r*Nat.gcd i j) I G

theorem jump_map (i r : ℕ) (f : ℕ → ℕ) (I : List ℕ) :
    jump i r I (I.map f) = I.map (update f i r) := by
  unfold jump
  induction I <;> simp_all [update]

def solve : List ℕ → ℕ → ℕ → ℕ → List ℕ → ℕ
  | [],s,k,_,_ => if s = 0 ∧ k = 0 then 1 else 0
  | i::I,s,k,B,G =>
    ∑ b ∈ range (k+1),
      let r := k-b
      if i*r ≤ s ∧ r*off i ≤ B then
        factor s i r * 2^(U i r + r*G.headD 0) *
          solve I (s-i*r) b (B-r*off i) (jump i r I G.tail)
      else 0

theorem solve_ok {I : List ℕ} (n : I.Nodup) (h : ∀ i ∈ I, 2 ≤ i)
    (s k B : ℕ) (f : ℕ → ℕ) : solve I s k B (I.map f) = total I s k B f := by
  induction I generalizing s k B f with
  | nil => rw [terminal,solve]
  | cons i I ih =>
    obtain ⟨u,v⟩ := List.nodup_cons.mp n
    obtain ⟨a,t⟩ := List.forall_mem_cons.mp h
    rw [solve,total,Mark.decompose s k i (by omega)]
    apply sum_congr rfl
    intro b _
    rw [peel f a u]
    simp only [List.map_cons,List.headD_cons,List.tail_cons,jump_map,ih v t,coeff]

theorem merge {I : List ℕ} (n : I.Nodup) (h : ∀ i ∈ I, 2 ≤ i)
    (s k B : ℕ) {f g : ℕ → ℕ} (e : ∀ i ∈ I, f i = g i) :
    total I s k B f = total I s k B g := by
  rw [← solve_ok n h,← solve_ok n h,List.map_congr_left e]

end GraphCounts.BitLayer.BulkDP
