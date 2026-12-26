import GraphCounts.PrimeThreshold

namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode

noncomputable def witness (p : ℕ) (R : Histogram) := R.toList.map (p * ·)

variable {n p x : ℕ} {R T : Histogram} {J P : List ℕ}

theorem witness_sum (p : ℕ) (R : Histogram) : (witness p R).sum = p*R.sum := by
  have e (L : List ℕ) : (L.map (p * ·)).sum = p*L.sum := by
    induction L <;> simp_all [mul_add]
  rw [witness,e,Multiset.sum_toList]

theorem witness_read (g : Nat.Prime p) (h : 0 < x) (l : (word x).headD 0 < p)
    (R : Histogram) : F x (witness p R) = F x R.toList := by
  have a := below_head (word_valid x) l g
  rw [word_prod h] at a
  rw [F,witness,List.map_map,F]
  apply congrArg List.sum
  apply List.map_congr_left
  intro y _
  change Nat.gcd x (p*y) = Nat.gcd x y
  rw [Nat.gcd_comm,Nat.Coprime.gcd_mul_left_cancel _ (g.coprime_iff_not_dvd.mpr a),
    Nat.gcd_comm]

theorem witness_budget (h : R ∈ smoothBags n p (p+1)) :
    (witness p R).sum + R.sum ≤ n := by
  rw [witness_sum,← Nat.succ_mul]
  exact ((smooth_mem (Nat.succ_pos _)).mp h).1

theorem witness_reach (e : OnePass.order n = P ++ J) (u : J ≠ [])
    (a : ∀ x, 0 < x → p*x ≤ n → p*x ∈ P) (h : R ∈ smoothBags n p (p+1)) :
    Reach n (J,state n J (witness p R)) := by
  have b := witness_budget h
  refine ⟨u,P,witness p R,e,by omega,?_,rfl⟩
  intro i hi
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
  have t := Multiset.mem_toList.mp hx
  apply a _ ((((smooth_mem (Nat.succ_pos p)).mp h).2 x t).1)
  rw [witness_sum] at b
  exact (Nat.mul_le_mul_left p (Multiset.le_sum_of_mem t)).trans (by omega)

theorem clip_agree {L K : List ℕ} (e : state n J L = state n J K)
    (a : x ∈ J) (s : x ≤ n-L.sum) : F x L = F x K := by
  have d : n-L.sum = n-K.sum := congrArg Prod.fst e
  have t := congrArg Prod.snd e
  simp only [state,vector,trim_map] at t
  have f := List.map_inj_left.mp t x a
  simpa [clip,s,s.trans_eq d] using f

def Visible (n p : ℕ) (U : Histogram) :=
  ∀ i ∈ U, 0 < i ∧ (word i).headD 0 < p ∧ p*U.sum + i ≤ n

theorem visible_of_budget (u : R ∈ smoothBags n p (p+1)) : Visible n p R := by
  intro i hi
  obtain ⟨b,a⟩ := (smooth_mem (Nat.succ_pos _)).mp u
  rw [Nat.succ_mul] at b
  exact ⟨(a _ hi).1,(a _ hi).2,(Nat.add_le_add_left (Multiset.le_sum_of_mem hi) _).trans b⟩

theorem visible_inj (g : Nat.Prime p)
    (a : ∀ x, 0 < x → x ≤ n → (word x).headD 0 < p → x ∈ J)
    (h : Visible n p R) (k : Visible n p T)
    (e : state n J (witness p R) = state n J (witness p T)) : R = T := by
  have d {U : Histogram} (u : Visible n p U) (i : ℕ) (hi : i ∈ U.toList) :
      (0 < i ∧ i ≤ n) ∧ (word i).headD 0 < p ∧ i ≤ n-(witness p U).sum := by
    have z := Multiset.mem_toList.mp hi
    obtain ⟨l,t,b⟩ := u i z
    rw [witness_sum]
    exact ⟨⟨l,by omega⟩,t,by omega⟩
  have y : n-(witness p R).sum = n-(witness p T).sum := congrArg Prod.fst e
  rw [← Multiset.coe_toList R,← Multiset.coe_toList T,Multiset.coe_eq_coe]
  apply gcd_separates (fun i hi => (d h i hi).1) (fun i hi => (d k i hi).1)
  intro i hi
  have z : (0 < i ∧ i ≤ n) ∧ (word i).headD 0 < p ∧ i ≤ n-(witness p R).sum := by
    rcases hi with l|l
    · exact d h i l
    · rw [y]; exact d k i l
  rw [← witness_read g z.1.1 z.2.1,← witness_read g z.1.1 z.2.1]
  exact clip_agree e (a _ z.1.1 z.1.2 z.2.1) z.2.2

theorem witness_inj (g : Nat.Prime p)
    (a : ∀ x, 0 < x → x ≤ n → (word x).headD 0 < p → x ∈ J)
    (h : R ∈ smoothBags n p (p+1)) (k : T ∈ smoothBags n p (p+1))
    (e : state n J (witness p R) = state n J (witness p T)) : R = T := by
  exact visible_inj g a (visible_of_budget h) (visible_of_budget k) e

end GraphCounts.BitLayer.OnePass.Cut
