import GraphCounts.PrimeRoundValue

/-! Split a set of lengths at the midpoint of the interval of possible
next primes. Empty children are suppressed. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


def Built (S : ℕ) (T : Finset ℕ) (H : ℕ) :=
  ∃ t, Admissible S t ∧ (labels t).Nodup ∧ (∀ i, i ∈ labels t ↔ i ∈ T) ∧ levels t ≤ H

def Under (S g d i : ℕ) :=
  i ≤ S ∧ g ∣ i ∧ 0 < i/g ∧ i/g < 2^d

variable {S g p d H : ℕ} {T : Finset ℕ}

theorem built_mono {K : ℕ} (h : Built S T H) (v : H ≤ K) : Built S T K := by
  obtain ⟨t,a,b,c,l⟩ := h
  exact ⟨t,a,b,c,l.trans v⟩

theorem built_split (a : 0 < g) (b : 0 < p) (e : T.Nonempty)
    (h : ∀ i ∈ T, Under S g d i)
    (l : ∀ U ⊆ T, U.Nonempty → (∀ i ∈ U, p ≤ (word (i/g)).headD 0) → Built S U H)
    (r : ∀ U ⊆ T, U.Nonempty → (∀ i ∈ U, (word (i/g)).headD 0 < p) → Built S U H) :
    Built S T (H+1) := by
  let A := T.filter fun i => p ≤ (word (i/g)).headD 0
  let B := T.filter fun i => (word (i/g)).headD 0 < p
  have y : ∀ i ∈ A, p ≤ (word (i/g)).headD 0 := fun _ w => (mem_filter.mp w).2
  have z : ∀ i ∈ B, (word (i/g)).headD 0 < p := fun _ w => (mem_filter.mp w).2
  by_cases v : A.Nonempty
  · by_cases u : B.Nonempty
    · obtain ⟨L,t,o,i,k⟩ := l A (filter_subset _ _) v y
      obtain ⟨R,w,s,j,f⟩ := r B (filter_subset _ _) u z
      have l' (x) (hx : x ∈ labels L) := (i x).mp hx
      have r' (x) (hx : x ∈ labels R) := (j x).mp hx
      refine ⟨.fork g p L R,⟨a,b,?_,?_,t,w⟩,List.nodup_append.mpr ⟨o,s,?_⟩,?_,?_⟩
      · intro x hx
        obtain ⟨c,d',q,_⟩ := h x (mem_filter.mp (l' x hx)).1
        exact ⟨c,d',q,y _ (l' x hx)⟩
      · intro x hx
        obtain ⟨c,d',q,_⟩ := h x (mem_filter.mp (r' x hx)).1
        exact ⟨c,d',q,z _ (r' x hx)⟩
      · intro x hx _ hy rfl
        exact not_lt_of_ge (y x (l' x hx)) (z x (r' x hy))
      · intro x
        simp only [labels,List.mem_append,i,j,A,B,mem_filter]
        by_cases q : x ∈ T <;> simp [q]
        omega
      · rw [levels]; omega
    · apply built_mono (l T (Subset.refl _) e _) (Nat.le_succ _)
      exact fun i hi => le_of_not_gt fun q => u ⟨i,mem_filter.mpr ⟨hi,q⟩⟩
  · apply built_mono (r T (Subset.refl _) e _) (Nat.le_succ _)
    exact fun i hi => lt_of_not_ge fun q => v ⟨i,mem_filter.mpr ⟨hi,q⟩⟩

end
end GraphCounts.BitLayer.OnePass.Cut
