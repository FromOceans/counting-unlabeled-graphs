import GraphCounts.BulkDirect

/-! Sum all cycle counts at the same time, including fixed points.
A suffix problem has just the remaining size and a vector of gcd sums. -/
namespace GraphCounts.BitLayer.OnePass
open Finset Mark Decode BulkDP
open scoped Classical
noncomputable section

def shapes (I : List ℕ) (s : ℕ) :=
  ((univ : Finset (Nat.Partition s)).image (·.parts)).filter
    (fun R => ∀ x ∈ R, x ∈ I)

variable {R : Shape} {I : List ℕ} {i r s : ℕ}

theorem member : R ∈ shapes I s ↔ Positive R ∧ R.sum = s ∧ ∀ x ∈ R, x ∈ I := by
  rw [shapes,mem_filter]
  constructor
  · rintro ⟨h,v⟩
    obtain ⟨P,_,rfl⟩ := mem_image.mp h
    exact ⟨fun _ hx => P.parts_pos hx,P.parts_sum,v⟩
  · rintro ⟨hp,h,u⟩
    exact ⟨mem_image.mpr ⟨⟨R,fun {_} hx => hp _ hx,h⟩,mem_univ _,rfl⟩,u⟩

def cost (f : ℕ → ℕ) (R : Shape) := number R * 2^(energy R.toList + field f R)
def answer (I : List ℕ) (s : ℕ) (f : ℕ → ℕ) :=
  ∑ R ∈ shapes I s, cost f R

theorem all_shapes (h : ∀ x, 1 ≤ x → x ≤ s → x ∈ I) :
    answer I s (fun _ => 0) = s.factorial * a s := by
  have t : shapes I s = (univ : Finset (Nat.Partition s)).image (·.parts) := by
    apply filter_true_of_mem
    intro R e x hx
    obtain ⟨P,_,rfl⟩ := mem_image.mp e
    exact h x (P.parts_pos hx) ((Multiset.le_sum_of_mem hx).trans_eq P.parts_sum)
  rw [answer,t,sum_image (fun _ _ _ _ e => Nat.Partition.ext e),burnside,
    ← sum_fiberwise_of_maps_to (g := shape) (t := univ) (fun _ _ => mem_univ _)]
  apply sum_congr rfl
  intro P _
  change _ = ∑ p ∈ classOf P, 2^E p
  rw [class_weight]
  simp [cost,field,number,typeWeight,P.parts_sum]

theorem strip_size (h : R ∈ shapes (i::I) s) :
    i * R.count i + (strip i R).sum = s := by
  rw [← addBack_sum,strip_decomp,(member.mp h).2.1]

theorem insert_shape (hi : 0 < i) (fresh : i ∉ I) (v : i*r ≤ s)
    (h : R ∈ shapes I (s-i*r)) :
    addBack i r R ∈ (shapes (i::I) s).filter (fun X => X.count i = r) := by
  obtain ⟨p,t,u⟩ := member.mp h
  have n : i ∉ R := fun e => fresh (u _ e)
  rw [mem_filter,member,addBack_sum]
  refine ⟨⟨positive_addBack hi p _,by omega,fun x hx => ?_⟩,?_⟩
  · rcases Multiset.mem_add.mp hx with e|e
    · exact List.mem_cons.mpr (.inl (Multiset.eq_of_mem_replicate e))
    · exact List.mem_cons.mpr (.inr (u x e))
  · simp [addBack,Multiset.count_eq_zero_of_notMem n]

theorem remove_shape (h : R ∈ shapes (i::I) s) :
    strip i R ∈ shapes I (s-i*R.count i) := by
  obtain ⟨p,_,u⟩ := member.mp h
  have e := strip_size h
  rw [member]
  refine ⟨fun x hx => p _ (Multiset.mem_filter.mp hx).1,by omega,?_⟩
  intro x hx
  obtain ⟨a,b⟩ := Multiset.mem_filter.mp hx
  exact (List.mem_cons.mp (u x a)).resolve_left b

end
end GraphCounts.BitLayer.OnePass
