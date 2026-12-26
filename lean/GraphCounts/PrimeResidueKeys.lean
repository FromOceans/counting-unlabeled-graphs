import GraphCounts.PrimeVanishingError

/-! Project away the lengths divisible by q. Only distinct projections
are kept, so each input passes at most one test per modulus. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


variable {n q d k : ℕ} {L : List ℕ} {P : Finset ℕ}

def residueKey (q : ℕ) (L : List ℕ) (i : ℕ) := if q ∣ i then 0 else L.count i

def residueKeys (n q : ℕ) : Finset (ℕ → ℕ) :=
  univ.image (fun p : Nat.Partition n => residueKey q p.parts.toList)

def withinBox (n : ℕ) (L : List ℕ) := ∀ i ∈ Icc 1 n, L.count i*i ≤ n

def passesKey (n q : ℕ) (L : List ℕ) := withinBox n L ∧ residueKey q L ∈ residueKeys n q

theorem legal_pass (u : OnMenu n L) (t : n = L.sum) (q : ℕ) : passesKey n q L := by
  let p : Nat.Partition n := ⟨(L : Histogram),fun {i} w => (u i (Multiset.mem_coe.mp w)).1,
    by simpa using t.symm⟩
  have y : p.parts.toList.Perm L := Multiset.coe_eq_coe.mp (by rw [Multiset.coe_toList])
  constructor
  · intro i w
    have z := single_le_sum (f := fun j => L.count j*j) (fun _ _ => Nat.zero_le _) w
    rw [menu_mass u,← t] at z
    exact z
  · exact mem_image.mpr ⟨p,mem_univ _,by funext i; simp [residueKey,y.count_eq]⟩

theorem residue_mod (u : OnMenu n L) (a : passesKey n q L) : n ≡ L.sum [MOD q] := by
  obtain ⟨p,_,e⟩ := mem_image.mp a.2
  have h (i : ℕ) :
      p.parts.toList.count i*i ≡ L.count i*i [MOD q] := by
    by_cases z : q ∣ i
    · exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right z _)).trans
        (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right z _)).symm
    · have b : p.parts.toList.count i = L.count i := by
        simpa only [residueKey,if_neg z] using congrFun e i
      rw [b]
  have y (S : Finset ℕ) : (∑ i ∈ S, p.parts.toList.count i*i) ≡
      (∑ i ∈ S, L.count i*i) [MOD q] := by
    induction S using Finset.induction_on with
    | empty => rfl
    | @insert i S w ih =>
      rw [sum_insert w,sum_insert w]; exact (h i).add ih
  simpa only [parts_mass,menu_mass u] using y (Icc 1 n)

theorem box_weight (u : OnMenu n L) (a : withinBox n L) : L.sum ≤ n^2 := by
  have y := sum_le_card_nsmul (Icc 1 n) (fun i => L.count i*i) n a
  rw [menu_mass u,Nat.card_Icc,smul_eq_mul,Nat.add_sub_cancel,← sq] at y
  exact y

def passed (P : Finset ℕ) (n : ℕ) (L : List ℕ) := P.filter fun q => passesKey n q L

theorem few_pass (u : OnMenu n L) (a : n ≠ L.sum) (v : 0 < n)
    (p : ∀ q ∈ P, q.Prime ∧ d ≤ q) (b : n^2 < d^(k+1)) :
    (passed P n L).card ≤ k := by
  by_contra! h
  let S := passed P n L
  obtain ⟨q,g⟩ := card_pos.mp (by omega : 0 < (passed P n L).card)
  have y := box_weight u (mem_filter.mp g).2.1
  have m (q) (w : q ∈ S) := p q (mem_filter.mp w).1
  have d0 : 0 < d := by by_contra! l; simp [Nat.eq_zero_of_le_zero l] at b
  have r : d^(k+1) ≤ ∏ q ∈ S, q := by
    apply (Nat.pow_le_pow_right d0 h).trans
    rw [← prod_const]
    exact prod_le_prod' (fun q w => (m q w).2)
  have z : ∏ q ∈ S, q ∣ (n-L.sum) + (L.sum-n) := by
    apply prod_primes_dvd _ (fun q w => (m q w).1.prime)
    intro r w
    have t := residue_mod u (mem_filter.mp w).2
    rcases le_total n L.sum with f|f
    · rw [Nat.sub_eq_zero_of_le f,zero_add]
      exact (Nat.modEq_iff_dvd' f).mp t
    · rw [Nat.sub_eq_zero_of_le f,add_zero]
      exact (Nat.modEq_iff_dvd' f).mp t.symm
  have := r.trans (Nat.le_of_dvd (by omega) z)
  have : n ≤ n^2 := by nlinarith
  omega

end
end GraphCounts.BitLayer.OnePass.Cut
