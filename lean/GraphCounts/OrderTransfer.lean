import GraphCounts.OrderShapes

namespace GraphCounts.BitLayer.OnePass
open Finset Mark Decode BulkDP
open scoped Classical

variable {R : Shape} {I : List ℕ} {i r s : ℕ}

theorem positive_factor (h : 0 < i) (l : i*r ≤ s) :
    factor s i r * ((s-i*r).factorial * (i^r*r.factorial)) = s.factorial := by
  by_cases e : i = 1
  · subst i
    simp only [one_mul] at l
    unfold factor
    simp only [one_mul,one_pow]
    apply Nat.div_mul_cancel
    refine ⟨s.choose r,?_⟩
    rw [← Nat.choose_mul_factorial_mul_factorial l]
    ring
  exact factor_exact (by omega) l

theorem price (h : 0 < i) (v : i*r ≤ s) (n : i ∉ R)
    (p : Positive R) (e : R.sum = s-i*r) (f : ℕ → ℕ) :
    cost f (addBack i r R) = BulkDP.coeff s i r f * cost (update f i r) R := by
  have u := number_addBack h p n r
  rw [e,addBack_sum,e,Nat.add_sub_of_le v,← positive_factor h v] at u
  have eq : number (addBack i r R) = factor s i r * number R := by
    have pos : 0 < (s-i*r).factorial * (i^r*r.factorial) :=
      Nat.mul_pos (Nat.factorial_pos _) (Nat.mul_pos (pow_pos h _) (Nat.factorial_pos _))
    apply Nat.eq_of_mul_eq_mul_right pos
    linear_combination (norm := ring) u
  rw [cost,cost,eq,field_add,cycle_energy,field_update,BulkDP.coeff]
  simp only [pow_add]
  ring

theorem transfer (h : 0 < i) (fresh : i ∉ I) (v : i*r ≤ s) (f : ℕ → ℕ) :
    (∑ R ∈ (shapes (i::I) s).filter (fun X => X.count i = r), cost f R) =
      BulkDP.coeff s i r f * answer I (s-i*r) (update f i r) := by
  rw [answer,mul_sum]
  symm
  apply sum_bij (fun R _ => addBack i r R)
  · exact fun _ => insert_shape h fresh v
  · exact fun _ _ _ _ e => add_left_cancel e
  · intro R hr
    obtain ⟨t,e⟩ := mem_filter.mp hr
    subst r
    exact ⟨strip i R,remove_shape t,strip_decomp i R⟩
  · intro R hr
    obtain ⟨p,e,u⟩ := member.mp hr
    exact (price h v (fun a => fresh (u _ a)) p e f).symm

theorem recurrence (h : 0 < i) (fresh : i ∉ I) (s : ℕ) (f : ℕ → ℕ) :
    answer (i::I) s f = ∑ r ∈ range (s/i+1),
      BulkDP.coeff s i r f * answer I (s-i*r) (update f i r) := by
  have g (R) (hr : R ∈ shapes (i::I) s) : R.count i ∈ range (s/i+1) := by
    rw [mem_range,Nat.lt_succ_iff,Nat.le_div_iff_mul_le h,mul_comm]
    have := strip_size hr
    omega
  rw [answer,← sum_fiberwise_of_maps_to g]
  apply sum_congr rfl
  intro r hr
  have v := (Nat.le_div_iff_mul_le h).mp (Nat.le_of_lt_succ (mem_range.mp hr))
  exact transfer h fresh (by rwa [mul_comm]) _

theorem answer_nil (s : ℕ) (f : ℕ → ℕ) : answer [] s f = if s = 0 then 1 else 0 := by
  have e : shapes [] s = if s = 0 then {0} else ∅ := by
    ext R
    rw [member]
    have u : (∀ x ∈ R, x ∈ ([] : List ℕ)) → R = 0 := fun t =>
      Multiset.eq_zero_of_forall_notMem (fun x hx => List.not_mem_nil (t x hx))
    split
    · next h =>
      rw [mem_singleton]
      refine ⟨fun t => u t.2.2,?_⟩
      rintro rfl
      simp [Positive,h]
    · next h =>
      simp only [notMem_empty,iff_false]
      rintro ⟨_,l,a⟩
      rw [u a] at l
      exact h l.symm
  rw [answer,e]
  split <;> simp [cost,number,z,energy,field]

end GraphCounts.BitLayer.OnePass
