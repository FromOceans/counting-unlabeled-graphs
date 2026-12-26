import GraphCounts.PrimeSeparate

/-! At the end of the p block every length with prime factors below p
is still available. All lengths divisible by p have been processed. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical

variable {n p x : ℕ} {R : Histogram}

theorem cut_at (p : ℕ) (I : List ℕ)
    (u : I.Pairwise (fun i j => BulkDP.key j ≤ BulkDP.key i)) :
    ∃ P J : List ℕ, I = P ++ J ∧
      (∀ i ∈ P, p ≤ (BulkDP.key i).headD 0) ∧ (∀ j ∈ J, (BulkDP.key j).headD 0 < p) := by
  induction I with
  | nil => exact ⟨[],[],rfl,by simp,by simp⟩
  | cons i I ih =>
    obtain ⟨a,b⟩ := List.pairwise_cons.mp u
    by_cases e : p ≤ (BulkDP.key i).headD 0
    · obtain ⟨P,J,r,l,t⟩ := ih b
      exact ⟨i::P,J,by rw [r]; rfl,List.forall_mem_cons.mpr ⟨e,l⟩,t⟩
    · exact ⟨[],i::I,rfl,by simp,List.forall_mem_cons.mpr
        ⟨lt_of_not_ge e,fun j hj => (head_le (a j hj)).trans_lt (lt_of_not_ge e)⟩⟩

theorem threshold (n : ℕ) (g : Nat.Prime p) (v : 5 ≤ p) :
    ∃ P J : List ℕ, OnePass.order n = P ++ J ∧ J ≠ [] ∧
      (∀ x, 0 < x → p*x ≤ n → p*x ∈ P) ∧
      (∀ x, 0 < x → x ≤ n → (word x).headD 0 < p → x ∈ J) := by
  obtain ⟨P,J,e,l,t⟩ := cut_at p _ (sorted_order n)
  have f (x : ℕ) (a : 1 < x) (b : x ≤ n) : x ∈ P ++ J := by
    rw [← e]
    exact (BulkDP.order_menu n).covers x a (by omega)
  refine ⟨P,J++[1],by simp [OnePass.order,e],by simp,?_,?_⟩
  · intro x hx u
    have d := Nat.le_mul_of_pos_right p hx
    refine (List.mem_append.mp (f _ (by omega) u)).resolve_right (fun h => ?_)
    have a := t _ h
    rw [BulkDP.key,if_neg (by omega)] at a
    have k := below_head (word_valid (p*x)) a g
    rw [word_prod (by omega)] at k
    exact k (dvd_mul_right _ _)
  · intro x hx u r
    by_cases c : x = 1
    · simp [c]
    apply List.mem_append.mpr
    left
    refine (List.mem_append.mp (f _ (by omega) u)).resolve_left (fun h => ?_)
    have a := l _ h
    rw [BulkDP.key] at a
    split at a
    · simp at a; omega
    · exact (not_le_of_gt r) a

noncomputable def smoothBags (n p scale : ℕ) :=
  (range (n+1)).biUnion fun s =>
    (OnePass.shapes (List.range (n+1)) s).filter fun R =>
      scale*R.sum ≤ n ∧ ∀ x ∈ R, (word x).headD 0 < p

theorem smooth_mem {k : ℕ} (v : 0 < k) :
    R ∈ smoothBags n p k ↔ k*R.sum ≤ n ∧ ∀ x ∈ R, 0 < x ∧ (word x).headD 0 < p := by
  constructor
  · intro h
    obtain ⟨s,_,a⟩ := mem_biUnion.mp h
    obtain ⟨u,z,b⟩ := mem_filter.mp a
    exact ⟨z,fun x hx => ⟨(OnePass.member.mp u).1 _ hx,b _ hx⟩⟩
  · rintro ⟨z,b⟩
    have l := (Nat.le_mul_of_pos_left _ v).trans z
    refine mem_biUnion.mpr ⟨R.sum,mem_range.mpr (by omega),mem_filter.mpr
      ⟨OnePass.member.mpr ⟨fun x hx => (b x hx).1,rfl,?_⟩,z,fun x hx => (b x hx).2⟩⟩
    intro x hx
    exact List.mem_range.mpr (Nat.lt_succ_of_le ((Multiset.le_sum_of_mem hx).trans l))

end GraphCounts.BitLayer.OnePass.Cut
