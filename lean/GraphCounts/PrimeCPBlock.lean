import GraphCounts.PrimeCPRank

/-! No factor of n is lost if the chosen inputs have a common weight. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section

variable {n a b s r e : ℕ} {P J : List ℕ} {S : Finset Histogram}
    {f : Fin s → ℕ → ℕ → ℚ} {ι : Type} [Fintype ι]

theorem cp_block (rep : ProductApprox n e f) (h : Paired n a b P J S)
    (X : ι → Histogram) (u : ∀ i, X i ∈ S) (w : ∀ i j, (X i).sum = (X j).sum)
    (size : Fintype.card ι ≤ 2^r)
    (sep : ∀ i j, i ≠ j → 2*G (X i).toList (X j).toList + (2*r+4*e+1) ≤
      G (X i).toList (X i).toList + G (X j).toList (X j).toList) :
    Fintype.card ι ≤ s := by
  let L := fun i => witness a (X i)
  let K := fun i => rightList n a b (X i)
  let F : Matrix ι ι ℚ := Matrix.of (fun i j => tensor n (L i) (K j))
  have l (i) := paired_left h (u i)
  have k (i) := paired_right h (u i)
  apply le_trans _ (product_minor_rank f n L K P J h.disj (fun i x y => (l i x y).2)
    (fun i x y => (k i x y).2))
  have z (i j : ι) : F i j = pairRow n a b (X i) * 2^G (X i).toList (X j).toList *
      pairCol n a b (X j) := (paired_entry h (u i) (u j)).trans (if_pos (w i j))
  apply distorted_rank _ F (fun i => pairRow n a b (X i)) (fun i => pairCol n a b (X i))
    (fun i j => G (X i).toList (X j).toList) _ _ (fun i => z i i) (fun i j => (z i j).le)
    size sep
  · intro i j
    have y : (L i ++ K j).sum = n := by
      rw [List.sum_append,witness_sum,w i j]
      exact paired_weight h (u j)
    have p (x) (hx : x ∈ L i ++ K j) : 0 < x :=
      (List.mem_append.mp hx).elim (fun v => (l i x v).1) (fun v => (k j x v).1)
    have t : F i j = tensor n (L i ++ K j) [] := by simp [F,tensor]
    rw [t]
    exact rep _ p y
  · intro i
    have := z_list_pos _ (fun x hx => (l i x hx).1)
    have := Nat.factorial_pos n
    unfold pairRow
    positivity
  · intro i
    have := z_list_pos _ (fun x hx => (k i x hx).1)
    unfold pairCol
    positivity

theorem copy_left (q : ℕ) (R : Histogram) (L : List ℕ) :
    G (q • R).toList L = q * G R.toList L := by
  induction q with
  | zero => simp [G]
  | succ q ih =>
    have p : ((q+1) • R).toList.Perm ((q • R).toList ++ R.toList) := by
      rw [← Multiset.coe_eq_coe,← Multiset.coe_add]
      simp [succ_nsmul]
    change (((q+1) • R).toList.map (fun x => F x L)).sum = _
    rw [(p.map _).sum_eq]
    change G (_ ++ _) L = _
    rw [G_append,ih,Nat.succ_mul]

theorem copy_both (q : ℕ) (R T : Histogram) :
    G (q • R).toList (q • T).toList = q^2 * G R.toList T.toList := by
  rw [copy_left,G_symm,copy_left,G_symm]
  ring

end
end GraphCounts.BitLayer.OnePass.Cut
