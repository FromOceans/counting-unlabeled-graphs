import GraphCounts.ExcessMenu
import GraphCounts.OffsetDecode

/-! The short list enumeration gives exactly the high part of the
coefficient. Sorting identifies each permutation fiber with its
cycle partition, whose cardinality is given by the centralizer. -/
namespace GraphCounts.BitLayer.Excess
open Finset Decode
open Extremal (family)

def shortSum (d k t B : ℕ) :=
  ∑ L ∈ (lists k (d+k) 2 B).filter (fun L => t < energy L - k.choose 2),
    (d+k).factorial / z L * 2^(energy L-k.choose 2)

noncomputable def sorted {s : ℕ} (p : PermN s) :=
  (shape p).parts.sort (· ≤ ·)

theorem sorted_parts {s : ℕ} (p : PermN s) :
    (sorted p : Multiset ℕ) = (shape p).parts := Multiset.sort_eq _ _

theorem sorted_orbits {s : ℕ} (p : PermN s) : E p = energy (sorted p) :=
  energy_eq_orbits (sorted_parts p)

theorem sorted_eq {s : ℕ} {p : PermN s} {L : List ℕ} (a : L.Pairwise (· ≤ ·)) :
    sorted p = L ↔ (shape p).parts = (L : Multiset ℕ) := by
  rw [← sorted_parts]
  refine ⟨fun h => by rw [h],fun h => ?_⟩
  exact List.Perm.eq_of_sorted (fun _ _ _ _ i j => le_antisymm i j)
    (Multiset.sort_sorted _ _) a (Multiset.coe_eq_coe.mp h)

theorem fiber_size {d k t : ℕ} {L : List ℕ} (l : L.length = k)
    (s : L.sum = d+k) (u : ∀ x ∈ L, 2 ≤ x) (a : L.Pairwise (· ≤ ·))
    (b : t < energy L - k.choose 2) :
    (((family d k).filter (fun p => t < exponent (d := d) (k := k) p)).filter
      (fun p => sorted p = L)).card = (d+k).factorial / z L := by
  let P : Nat.Partition (d+k) := ⟨(L : Multiset ℕ),fun {i} h =>
    lt_of_lt_of_le (by decide : 0 < 2) (u i (Multiset.mem_coe.mp h)),by simpa using s⟩
  have e : (((family d k).filter (fun p => t < exponent (d := d) (k := k) p)).filter
      (fun p => sorted p = L)) = classOf P := by
    ext p
    simp only [classOf,mem_filter,mem_univ,true_and]
    have g : sorted p = L ↔ shape p = P := by
      rw [sorted_eq a,Nat.Partition.ext_iff]
    refine ⟨fun h => g.mp h.2,fun h => ⟨⟨?_,?_⟩,g.mpr h⟩⟩
    · rw [Extremal.member_iff,h]
      apply mem_filter.mpr
      exact ⟨mem_univ _,by simpa [P] using l,by simpa [P] using u⟩
    · rwa [exponent,sorted_orbits,g.mpr h]
  have y : P.parts.toList.Perm L := Multiset.coe_eq_coe.mp (Multiset.coe_toList _)
  have f := class_formula P
  rw [z_perm y] at f
  have i : 0 < z L := by
    by_contra! h
    rw [show z L = 0 by omega,mul_zero] at f
    exact (Nat.factorial_pos _).ne f
  rw [e,Nat.div_eq_of_eq_mul_left i f.symm]

theorem short_sum_ok {d k B : ℕ} (a : k ≤ d) :
    shortSum d k (threshold k (d-k) B) B = high d k (threshold k (d-k) B) := by
  let t := threshold k (d-k) B
  let S := (family d k).filter (fun p => t < exponent (d := d) (k := k) p)
  let T := (lists k (d+k) 2 B).filter (fun L => t < energy L - k.choose 2)
  have g (p) (hp : p ∈ S) : sorted p ∈ T := by
    obtain ⟨m,w⟩ := mem_filter.mp hp
    have c := (mem_filter.mp ((Extremal.member_iff p).mp m)).2
    have l : (sorted p).length = k := by rw [← Multiset.coe_card,sorted_parts,c.1]
    have s : (sorted p).sum = d+k := by rw [← Multiset.sum_coe,sorted_parts,(shape p).parts_sum]
    have u : ∀ x ∈ sorted p, 2 ≤ x := fun x hx => c.2 x ((Multiset.mem_sort (· ≤ ·)).mp hx)
    rw [exponent,sorted_orbits] at w
    exact mem_filter.mpr ⟨(mem_lists _ _ _ _ _).mpr
      ⟨l,s,u,Multiset.sort_sorted _ _,small_waste u l (by omega) w⟩,w⟩
  have j : high d k t = ∑ p ∈ S, 2^(exponent (d := d) (k := k) p) := by
    unfold S
    rw [high,sum_filter]
  change (∑ L ∈ T, (d+k).factorial / z L * 2^(energy L-k.choose 2)) = high d k t
  rw [j,← sum_fiberwise_of_maps_to (g := sorted) g]
  apply sum_congr rfl
  intro L h
  obtain ⟨m,w⟩ := mem_filter.mp h
  obtain ⟨l,s,u,v,_⟩ := (mem_lists _ _ _ _ _).mp m
  rw [← fiber_size l s u v w,← smul_eq_mul,← sum_const]
  apply sum_congr rfl
  intro p hp
  rw [exponent,sorted_orbits,(mem_filter.mp hp).2]

end GraphCounts.BitLayer.Excess
