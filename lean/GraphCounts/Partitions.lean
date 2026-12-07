import GraphCounts.CycleBridge

namespace GraphCounts
noncomputable section
open Finset Equiv Decode
variable {n : ℕ}

/-- Full cycle partition on n, including fixed points. -/
def shape (p : PermN n) : Nat.Partition n where
  parts := p.partition.parts
  parts_pos := p.partition.parts_pos
  parts_sum := by rw [p.partition.parts_sum,Fintype.card_fin]

theorem z_perm {L R : List ℕ} (h : L.Perm R) : z L = z R := by
  have ht : L.toFinset = R.toFinset := by ext i; simp [h.mem_iff]
  rw [z_product,z_product,h.prod_eq,ht]
  congr 1
  exact prod_congr rfl (fun i _ => by rw [h.count_eq])

theorem energy_perm {L R : List ℕ} (h : L.Perm R) : energy L = energy R := by
  have hf (x : ℕ) : F x L = F x R := (h.map (Nat.gcd x)).sum_eq
  have ho : oddCount L = oddCount R := (h.map (fun x => x%2)).sum_eq
  have hg : G L L = G R R := by
    unfold G
    simp only [hf]
    exact (h.map _).sum_eq
  have he := energy_eq L
  rw [hg,ho,← energy_eq] at he
  omega

theorem separate_ones (P : Nat.Partition n) :
    ∃ L : List ℕ, L.sum ≤ n ∧ (∀ x ∈ L, 2 ≤ x) ∧
      P.parts = (L : Multiset ℕ) + Multiset.replicate (n-L.sum) 1 := by
  let S := P.parts.filter (fun x => 2 ≤ x)
  have hh : S + Multiset.replicate (P.parts.count 1) 1 = P.parts := by
    rw [← Multiset.filter_eq']
    have he : P.parts.filter (fun x => x = 1) = P.parts.filter (fun x => ¬ 2 ≤ x) := by
      apply Multiset.filter_congr
      intro x hx
      have := P.parts_pos hx
      omega
    rw [he]
    exact Multiset.filter_add_not _ _
  have hs := congrArg Multiset.sum hh
  rw [Multiset.sum_add,Multiset.sum_replicate,smul_eq_mul,mul_one,P.parts_sum] at hs
  refine ⟨S.toList,by rw [Multiset.sum_toList]; omega,?_,?_⟩
  · intro x hx
    exact (Multiset.mem_filter.mp (Multiset.mem_toList.mp hx)).2
  · rw [Multiset.coe_toList,Multiset.sum_toList,show n-S.sum = P.parts.count 1 by omega]
    exact hh.symm

def classOf (P : Nat.Partition n) := (univ : Finset (PermN n)).filter (fun p => shape p = P)

theorem class_formula (P : Nat.Partition n) :
    (classOf P).card * z P.parts.toList = n.factorial := by
  obtain ⟨L,hs,hl,he⟩ := separate_ones P
  have hp : P.parts.toList.Perm (List.replicate (n-L.sum) 1 ++ L) := by
    apply Multiset.coe_eq_coe.mp
    rw [Multiset.coe_toList,← Multiset.coe_add,Multiset.coe_replicate,add_comm,he]
  have eq : classOf P =
      (univ : Finset (PermN n)).filter (fun p => p.cycleType = (L : Multiset ℕ)) := by
    ext p
    simp only [classOf,mem_filter,mem_univ,true_and,Nat.Partition.ext_iff]
    change p.partition.parts = P.parts ↔ _
    rw [he]
    constructor
    · intro h
      rw [← Perm.filter_parts_partition_eq_cycleType,h,Multiset.filter_add,
        Multiset.filter_eq_self.mpr (show ∀ x ∈ (L : Multiset ℕ), 2 ≤ x by simpa using hl),
        Multiset.filter_eq_nil.mpr (by
          intro a ha
          rw [Multiset.eq_of_mem_replicate ha]; decide),add_zero]
    · intro h
      rw [Perm.parts_partition,← Perm.sum_cycleType,h,Fintype.card_fin,Multiset.sum_coe]
  rw [eq,z_perm hp]
  exact class_size n L hs hl

def typeWeight (P : Nat.Partition n) := n.factorial / z P.parts.toList * 2^energy P.parts.toList

theorem class_weight (P : Nat.Partition n) :
    ∑ p ∈ classOf P, 2^E p = typeWeight P := by
  have hz : 0 < z P.parts.toList := by
    by_contra! h
    have hh := class_formula P
    rw [show z P.parts.toList = 0 by omega,mul_zero] at hh
    exact (Nat.factorial_pos n).ne hh
  have hc := Nat.div_eq_of_eq_mul_left hz (class_formula P).symm
  unfold typeWeight
  rw [hc,← smul_eq_mul,← sum_const]
  apply sum_congr rfl
  intro p hp
  have ha := (mem_filter.mp hp).2
  have he : (P.parts.toList : Multiset ℕ) = p.partition.parts := by
    rw [Multiset.coe_toList,← ha]; rfl
  rw [energy_eq_orbits he]

theorem shape_cycles (p : PermN n) : cycles p = (shape p).parts.card := by
  have h : ((shape p).parts.toList : Multiset ℕ) = p.partition.parts :=
    Multiset.coe_toList _
  rw [cycles_eq_length h,← Multiset.coe_card,Multiset.coe_toList]

theorem A_partition (n c : ℕ) :
    A n c = ∑ P ∈ (univ : Finset (Nat.Partition n)).filter (fun P => P.parts.card = c),
      typeWeight P := by
  let s := (univ : Finset (PermN n)).filter (fun p => cycles p = c)
  let t := (univ : Finset (Nat.Partition n)).filter (fun P => P.parts.card = c)
  have hm (p) (hp : p ∈ s) : shape p ∈ t :=
    mem_filter.mpr ⟨mem_univ _,(shape_cycles p).symm.trans (mem_filter.mp hp).2⟩
  change (∑ p ∈ s, 2^E p) = ∑ P ∈ t, typeWeight P
  rw [← sum_fiberwise_of_maps_to (g := shape) hm]
  apply sum_congr rfl
  intro P hP
  rw [← class_weight]
  apply sum_congr _ (fun _ _ => rfl)
  ext p
  simp only [s,classOf,mem_filter,mem_univ,true_and,shape_cycles]
  exact ⟨fun h => h.2,fun h => ⟨by rw [h]; exact (mem_filter.mp hP).2,h⟩⟩

end
end GraphCounts
