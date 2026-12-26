import GraphCounts.BulkFactor

namespace GraphCounts.BitLayer.BulkDP
open Mark Decode Excess Finset
open scoped Classical

def allowed (I : List ℕ) (B : ℕ) (R : Shape) :=
  (∀ x ∈ R, x ∈ I) ∧ field off R ≤ B

noncomputable def term (I : List ℕ) (B : ℕ) (f : ℕ → ℕ) (R : Shape) :=
  if allowed I B R then number R * 2^(energy R.toList + field f R) else 0

noncomputable def total (I : List ℕ) (s k B : ℕ) (f : ℕ → ℕ) :=
  ∑ R ∈ types s k, term I B f R

def coeff (s i r : ℕ) (f : ℕ → ℕ) := factor s i r * 2^(U i r + r*f i)

variable {s i r B k : ℕ} {R : Shape} {I : List ℕ}

theorem allowed_step (n : i ∉ R) (l : r*off i ≤ B) :
    allowed (i::I) B (addBack i r R) ↔ allowed I (B-r*off i) R := by
  rw [allowed,allowed,field_add]
  constructor
  · rintro ⟨e,t⟩
    refine ⟨fun x hx => ?_,by omega⟩
    have a := List.mem_cons.mp (e x (Multiset.mem_add.mpr (.inr hx)))
    exact a.resolve_left (fun u => n (u ▸ hx))
  · rintro ⟨e,t⟩
    refine ⟨fun x hx => ?_,by omega⟩
    rcases Multiset.mem_add.mp hx with h|h
    · exact List.mem_cons.mpr (.inl (Multiset.eq_of_mem_replicate h))
    · exact List.mem_cons.mpr (.inr (e x h))

theorem term_step (f : ℕ → ℕ) (I : List ℕ) (h : 2 ≤ i) (l : i*r ≤ s)
    (w : r*off i ≤ B) (p : Positive R) (n : i ∉ R) (v : R.sum = s-i*r) :
    term (i::I) B f (addBack i r R) =
      coeff s i r f * term I (B-r*off i) (update f i r) R := by
  rw [term,term,allowed_step n w]
  split
  · rw [factor_number h l p n v,field_add,cycle_energy,field_update,coeff]
    simp only [pow_add]
    ring
  · rw [mul_zero]

theorem peel (f : ℕ → ℕ) (h : 2 ≤ i) (fresh : i ∉ I) (s k B b : ℕ) :
    let r := k-b
    (∑ R ∈ rest s k i b, term (i::I) B f (addBack i r R)) =
      if i*r ≤ s ∧ r*off i ≤ B then
        coeff s i r f * total I (s-i*r) b (B-r*off i) (update f i r)
      else 0 := by
  let r := k-b
  dsimp only
  split
  · next g =>
    rw [total,mul_sum,rest,sum_filter]
    apply sum_congr rfl
    intro R hr
    obtain ⟨hp,hs,_⟩ := mem_types.mp hr
    split
    · next n => exact term_step f I h g.1 g.2 hp n.1 hs
    · next n =>
      have a : ¬ allowed I (B-r*off i) R := fun e =>
        n ⟨fun t => fresh (e.1 _ t),g.1⟩
      rw [term,if_neg a,mul_zero]
  · next g =>
    apply sum_eq_zero
    intro R hr
    have a : ¬ allowed (i::I) B (addBack i (k-b) R) := by
      intro e
      have t := e.2
      rw [field_add] at t
      exact g ⟨(mem_filter.mp hr).2.2,by omega⟩
    rw [term,if_neg a]

end GraphCounts.BitLayer.BulkDP
