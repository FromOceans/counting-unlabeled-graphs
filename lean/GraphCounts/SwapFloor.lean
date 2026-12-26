import GraphCounts.TaperBudget
import GraphCounts.Partitions

/-! At support d+k, the k nontrivial cycles contain at least
2k-d transpositions. Each pair of transpositions supplies one
extra edge orbit beyond the common lower bound. -/
namespace GraphCounts.BitLayer.Taper
open Finset Decode

def forced (d i : ℕ) := (2*(i+1)-d).choose 2

theorem twos (L : List ℕ) (h : ∀ x ∈ L, 2 ≤ x) :
    3*L.length ≤ L.sum + L.count 2 := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at h
    have := ih h.2
    simp only [List.length_cons,List.sum_cons,List.count_cons]
    by_cases e : x = 2
    · simp [e]; omega
    · simp [e]; omega

theorem gcd_gain (x : ℕ) (L : List ℕ) (hx : 2 ≤ x) :
    L.length + (if x = 2 then L.count 2 else 0) ≤ F x L := by
  induction L with
  | nil => simp [F]
  | cons y ys ih =>
    change _ ≤ x.gcd y + F x ys
    have g := Nat.gcd_pos_of_pos_left y (show 0 < x by omega)
    simp only [List.length_cons,List.count_cons]
    by_cases u : x = 2
    · subst x
      by_cases e : y = 2
      · simp [e] at ih ⊢; omega
      · simp [e] at ih ⊢; omega
    · simp [u] at ih ⊢; omega

theorem extra_pairs (L : List ℕ) (h : ∀ x ∈ L, 2 ≤ x) :
    L.length.choose 2 + (L.count 2).choose 2 + L.length ≤ energy L := by
  induction L with
  | nil => decide
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at h
    have v := ih h.2
    have g := gcd_gain x xs h.1
    rw [energy,List.length_cons,Nat.choose_succ_succ,Nat.choose_one_right,List.count_cons]
    by_cases e : x = 2
    · subst x
      simp only [↓reduceIte,beq_self_eq_true] at g ⊢
      rw [Nat.choose_succ_succ,Nat.choose_one_right]
      simp only [← show 2 = Nat.succ 1 from rfl]
      omega
    · simp [e] at g ⊢; omega

theorem full_cycles {n : ℕ} (p : PermN n) (f : moved p = univ) :
    ∃ L : List ℕ, L.sum = n ∧ (∀ x ∈ L, 2 ≤ x) ∧
      L.length + deficit p = n ∧ E p = energy L := by
  let L := p.cycleType.toList
  have s : p.support.card = n := by rw [support_is_moved,f,card_univ,Fintype.card_fin]
  have m : (L : Multiset ℕ) = p.partition.parts := by
    rw [Equiv.Perm.parts_partition,s,Fintype.card_fin,Nat.sub_self,Multiset.replicate_zero,add_zero]
    exact Multiset.coe_toList _
  refine ⟨L,?_,?_,?_,energy_eq_orbits m⟩
  · rw [← Multiset.sum_coe,m,p.partition.parts_sum,Fintype.card_fin]
  · intro x hx
    exact Equiv.Perm.two_le_of_mem_cycleType (Multiset.mem_toList.mp hx)
  · rw [← cycles_eq_length m,add_comm]
    exact Nat.sub_add_cancel (cycles_le p)

theorem forced_pow {d i : ℕ} {p : PermN (col d i)} (a : deficit p = d) (e : moved p = univ) :
    2^(skip d + forced d i + (i+1)) ∣ normWeight p := by
  obtain ⟨L,s,h,b,u⟩ := full_cycles p e
  have v := twos L h
  have t := extra_pairs L h
  rw [a,col] at b
  rw [col] at s
  rw [show L.length = i+1 by omega] at t
  have g : forced d i ≤ (L.count 2).choose 2 := Nat.choose_le_choose 2 (by omega)
  rw [normWeight,u,a]
  apply Nat.pow_dvd_pow
  unfold col skip
  have z : (d+1).choose 2 + (d+1+i).choose 2 =
      (d+1+i)*d + (i+1).choose 2 := by
    nlinarith only [two_choose (d+1),two_choose (d+1+i),two_choose (i+1)]
  omega

theorem value_dvd (d i : ℕ) : 2^(pad d + (forced d i + (i+1))) ∣ value d i := by
  have u : 2^(skip d + forced d i + (i+1)) ∣ coeff d (col d i) := by
    apply dvd_sum
    intro p hp
    exact forced_pow (mem_filter.mp (mem_filter.mp hp).1).2 (mem_filter.mp hp).2
  rw [add_assoc,pow_add,← Short.factor] at u
  rw [value,pow_add]
  exact Nat.mul_dvd_mul_left _ (Nat.dvd_of_mul_dvd_mul_left (Nat.two_pow_pos _) u)

end GraphCounts.BitLayer.Taper
