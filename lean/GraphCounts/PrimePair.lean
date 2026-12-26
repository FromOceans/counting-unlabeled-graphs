import GraphCounts.PrimeRankBridge

/-! Scaled copies of a common alphabet on opposite sides of any cut.
Padding is allowed to vary with the weight block. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section

structure Paired (n a b : ℕ) (P J : List ℕ) (S : Finset Histogram) : Prop where
  left : 0 < a
  right : 0 < b
  separate : Nat.Coprime a b
  one : 1 ∈ J
  disj : P.Disjoint J
  budget : ∀ R ∈ S, (a+b)*R.sum ≤ n
  alphabet : ∀ R ∈ S, ∀ t ∈ R, 0 < t ∧ a.Coprime t ∧ b.Coprime t ∧ a*t ∈ P ∧ b*t ∈ J

def fill (n a b : ℕ) (R : Histogram) := n-(a+b)*R.sum
def rightList (n a b : ℕ) (R : Histogram) :=
  witness b R ++ List.replicate (fill n a b R) 1

variable {n a b : ℕ} {P J : List ℕ} {S : Finset Histogram} {R T : Histogram}

theorem paired_gcd (h : Paired n a b P J S) (r : R ∈ S) (t : T ∈ S) :
    G (witness a R) (witness b T) = G R.toList T.toList := by
  unfold G F witness
  simp only [List.map_map,Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x hx
  apply congrArg List.sum
  apply List.map_congr_left
  intro y hy
  have u := (h.alphabet R r x (Multiset.mem_toList.mp hx)).2.2.1
  have v := (h.alphabet T t y (Multiset.mem_toList.mp hy)).2.1
  rw [Nat.Coprime.gcd_mul_left_cancel _ (h.separate.mul_right v),
    Nat.Coprime.gcd_mul_left_cancel_right _ u]

theorem paired_cross (h : Paired n a b P J S) (r : R ∈ S) (t : T ∈ S) :
    G (witness a R) (rightList n a b T) =
      G R.toList T.toList + fill n a b T * R.card := by
  rw [G_symm,rightList,G_append,G_symm (witness b T),paired_gcd h r t]
  simp [G,F,witness,Function.comp_def]

theorem paired_weight (h : Paired n a b P J S) (t : T ∈ S) :
    a*T.sum + (rightList n a b T).sum = n := by
  have l := h.budget T t
  rw [rightList,List.sum_append,witness_sum,List.sum_replicate_nat,mul_one,fill]
  rw [add_mul] at *
  omega

theorem paired_left (h : Paired n a b P J S) (r : R ∈ S) :
    ∀ x ∈ witness a R, 0 < x ∧ x ∈ P := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  have z := h.alphabet R r i (Multiset.mem_toList.mp hi)
  exact ⟨Nat.mul_pos h.left z.1,z.2.2.2.1⟩

theorem paired_right (h : Paired n a b P J S) (t : T ∈ S) :
    ∀ x ∈ rightList n a b T, 0 < x ∧ x ∈ J := by
  intro x hx
  rcases List.mem_append.mp hx with u|u
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp u
    have z := h.alphabet T t i (Multiset.mem_toList.mp hi)
    exact ⟨Nat.mul_pos h.right z.1,z.2.2.2.2⟩
  · rw [(List.mem_replicate.mp u).2]
    exact ⟨Nat.one_pos,h.one⟩

def pairRow (n a b : ℕ) (R : Histogram) : ℚ :=
  (n.factorial : ℚ)*2^(energy (witness a R)+fill n a b R*R.card) / z (witness a R)

def pairCol (n a b : ℕ) (R : Histogram) : ℚ :=
  2^energy (rightList n a b R) / (z (rightList n a b R) : ℚ)

theorem paired_entry (h : Paired n a b P J S) (r : R ∈ S) (t : T ∈ S) :
    tensor n (witness a R) (rightList n a b T) =
    if R.sum = T.sum then pairRow n a b R * 2^G R.toList T.toList * pairCol n a b T
    else 0 := by
  have e : (witness a R ++ rightList n a b T).sum = n ↔ R.sum = T.sum := by
    rw [List.sum_append,witness_sum]
    have v := paired_weight h t
    exact ⟨fun l => Nat.mul_left_cancel h.left (Nat.add_right_cancel (l.trans v.symm)),
      fun l => by rwa [l]⟩
  have u : ∀ x ∈ witness a R, x ∉ rightList n a b T :=
    fun x hx hy => h.disj (paired_left h r x hx).2 (paired_right h t x hy).2
  simp only [tensor,e]
  split
  next eq =>
    have y : fill n a b T = fill n a b R := by rw [fill,fill,eq]
    rw [energy_join,paired_cross h r t,y,z_append u,pairRow,pairCol,Nat.cast_mul]
    simp only [pow_add,div_eq_mul_inv,mul_inv]
    ring
  · rfl

end
end GraphCounts.BitLayer.OnePass.Cut
