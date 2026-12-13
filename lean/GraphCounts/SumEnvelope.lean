import GraphCounts.JointCode

/-! A nonnegative sum pays for all terms and at least one event per term.
Its own charge also bounds the bit length of its result. These facts allow
a concrete enumeration to replace the unspecified order of a finite sum. -/
namespace GraphCounts.Arithmetic
open Finset Mark.Joint

theorem add_cost_size (x y : ℕ) : (x+y).size ≤ (Event.mk .add x y).cost := by
  have a := Nat.lt_size_self x
  have b := Nat.lt_size_self y
  have c := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right x.size y.size)
  have d := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_left y.size x.size)
  have e : (x+y).size ≤ 1+x.size+y.size := by
    apply Nat.size_le.mpr
    rw [show 1+x.size+y.size = x.size+y.size+1 by omega,pow_succ]
    omega
  exact e.trans (by change 1+x.size+y.size ≤ (1+x.size+y.size)^2; nlinarith)

theorem collect_lower (l : List (ℕ × ℕ)) :
    l.length + (l.map Prod.snd).sum ≤ (collect l).2 ∧
      (collect l).1.size ≤ (collect l).2 := by
  induction l with
  | nil => simp [collect]
  | cons x l ih =>
    have h := add_cost_size x.1 (collect l).1
    have p : 1 ≤ (Event.mk .add x.1 (collect l).1).cost :=
      Nat.one_le_pow _ _ (by omega)
    simp only [collect,List.length_cons,List.map_cons,List.sum_cons,Event.out,Op.eval]
    omega

theorem gather_lower {ι : Type} (s : Finset ι) (f : ι → ℕ × ℕ) :
    s.card + (∑ i ∈ s, (f i).2) ≤ (gather s f).2 ∧
      (gather s f).1 ≤ 2^(gather s f).2 := by
  have h := collect_lower (s.toList.map f)
  rw [List.length_map,Finset.length_toList,List.map_map,Finset.sum_map_toList] at h
  exact ⟨h.1,(Nat.size_le.mp h.2).le⟩

def sumCap (Q : ℕ → ℕ) (n : ℕ) := n*Q n + n*charge n

theorem sumCap_poly {Q} (h : NatPolynomial Q) : NatPolynomial (sumCap Q) :=
  (NatPolynomial.var.mul h).add (NatPolynomial.var.mul charge_poly)

theorem reorder_bound {ι : Type} [DecidableEq ι] {s : Finset ι}
    {l : List ι} (nd : l.Nodup) (eq : l.toFinset = s)
    (f g : ι → ℕ × ℕ) {Q : ℕ → ℕ} (hp : NatPolynomial Q)
    (hv : ∀ i ∈ s, (f i).1 = (g i).1)
    (hw : ∀ i ∈ s, (f i).2 ≤ Q (g i).2) :
    (collect (l.map f)).1 = (gather s g).1 ∧
    (collect (l.map f)).2 ≤ sumCap Q (gather s g).2 := by
  have val : (collect (l.map f)).1 = (gather s g).1 := by
    rw [collect_val,List.map_map,← List.sum_toFinset _ nd,eq,gather_val]
    exact sum_congr rfl hv
  obtain ⟨a,b⟩ := gather_lower s g
  have card := (Nat.le_add_right _ _).trans a
  have z := collect_cost _ (val.le.trans b)
  rw [List.map_map,← List.sum_toFinset _ nd,eq,List.length_map,
    ← List.toFinset_card_of_nodup nd,eq] at z
  refine ⟨val,z.trans (Nat.add_le_add ?_ (Nat.mul_le_mul_right _ card))⟩
  have each (i) (hi : i ∈ s) : (f i).2 ≤ Q (gather s g).2 := by
    apply (hw i hi).trans
    apply Decode.Row.poly_mono hp
    exact (single_le_sum (f := fun j => (g j).2) (fun _ _ => Nat.zero_le _) hi).trans
      ((Nat.le_add_left _ _).trans a)
  apply (sum_le_sum each).trans
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ card

end GraphCounts.Arithmetic
