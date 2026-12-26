import GraphCounts.FamilyShapes

/-! Mark a vertex in a cycle of length j. Removing the cycle
reduces both the support size and the number of parts. -/
namespace GraphCounts.BitLayer.Extremal
noncomputable section
open Finset Decode

def attachPart {s r j : ℕ} (e : j+r = s) (a : 2 ≤ j) (Q : Nat.Partition r) :
    Nat.Partition s where
  parts := j ::ₘ Q.parts
  parts_pos := by
    intro x hx
    rcases Multiset.mem_cons.mp hx with h|h
    · omega
    · exact Q.parts_pos h
  parts_sum := by rw [Multiset.sum_cons,Q.parts_sum,e]

theorem attach_weight {s r j : ℕ} (e : j+r = s) (a : 2 ≤ j) (Q : Nat.Partition r) :
    let P := attachPart e a Q
    (classOf P).card * (j * P.parts.count j) =
      (s.factorial / r.factorial) * (classOf Q).card := by
  let P := attachPart e a Q
  have w : P.parts = j ::ₘ Q.parts := rfl
  have m : P.parts.toList.Perm (j :: Q.parts.toList) := by
    apply Multiset.coe_eq_coe.mp
    rw [Multiset.coe_toList,w]
    change _ = j ::ₘ (Q.parts.toList : Multiset ℕ)
    rw [Multiset.coe_toList]
  have h : z P.parts.toList = j * P.parts.count j * z Q.parts.toList := by
    rw [z_perm m,z,w,Multiset.count_cons_self,← Multiset.coe_count,Multiset.coe_toList]
  have b : 0 < z Q.parts.toList := by
    by_contra! q
    have t := class_formula Q
    rw [show z Q.parts.toList = 0 by omega,mul_zero] at t
    exact (Nat.factorial_pos _).ne t
  apply Nat.eq_of_mul_eq_mul_right b
  rw [mul_assoc,mul_assoc (s.factorial / r.factorial),← h,class_formula P,class_formula Q,
    Nat.div_mul_cancel (Nat.factorial_dvd_factorial (show r ≤ s by omega))]

theorem part_sum {s r j : ℕ} (e : j+r = s) (a : 2 ≤ j) (k : ℕ) :
    (∑ P ∈ shapes s (k+1), (classOf P).card * (j*P.parts.count j)) =
      (s.factorial / r.factorial) * mass r k := by
  let S := (shapes s (k+1)).filter (fun P => j ∈ P.parts)
  have w : (∑ P ∈ shapes s (k+1), (classOf P).card * (j*P.parts.count j)) =
      ∑ P ∈ S, (classOf P).card * (j*P.parts.count j) := by
    symm
    apply sum_subset (filter_subset _ _)
    intro P h g
    have u : j ∉ P.parts := fun m => g (mem_filter.mpr ⟨h,m⟩)
    rw [Multiset.count_eq_zero_of_notMem u,mul_zero,mul_zero]
  rw [w,mass,mul_sum]
  symm
  apply sum_bij (fun Q _ => attachPart e a Q)
  · intro Q h
    obtain ⟨b,c⟩ := (mem_filter.mp h).2
    apply mem_filter.mpr
    refine ⟨mem_filter.mpr ⟨mem_univ _,?_,?_⟩,Multiset.mem_cons_self _ _⟩
    · change (j ::ₘ Q.parts).card = _
      rw [Multiset.card_cons,b]
    · intro x hx
      rcases Multiset.mem_cons.mp hx with rfl|i
      · exact a
      · exact c x i
  · intro Q _ R _ m
    have h : j ::ₘ Q.parts = j ::ₘ R.parts := congrArg Nat.Partition.parts m
    have z := congrArg (fun v : Multiset ℕ => v.erase j) h
    exact Nat.Partition.ext (by simpa using z)
  · intro P h
    obtain ⟨m,b⟩ := mem_filter.mp h
    obtain ⟨c,u⟩ := (mem_filter.mp m).2
    have w := Multiset.cons_erase b
    have t := congrArg Multiset.sum w
    rw [Multiset.sum_cons,P.parts_sum] at t
    let Q : Nat.Partition r := ⟨P.parts.erase j,
      fun hx => P.parts_pos (Multiset.mem_of_mem_erase hx),by omega⟩
    refine ⟨Q,mem_filter.mpr ⟨mem_univ _,?_,?_⟩,Nat.Partition.ext w⟩
    · have y := congrArg Multiset.card w
      rw [Multiset.card_cons,c] at y
      exact Nat.succ.inj y
    · exact fun x hx => u x (Multiset.mem_of_mem_erase hx)
  · exact fun Q _ => (attach_weight e a Q).symm

end
end GraphCounts.BitLayer.Extremal
