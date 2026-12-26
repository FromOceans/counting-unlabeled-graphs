import GraphCounts.PrimeWidth

namespace GraphCounts.BitLayer.OnePass.Cut

def boundary (i : ℕ) : Word := if i ≤ 4 then [] else word i

theorem sorted_order (B : ℕ) :
    (BulkDP.order B).Pairwise (fun i j => BulkDP.key j ≤ BulkDP.key i) := by
  let le := fun i j => decide (BulkDP.key j ≤ BulkDP.key i)
  have t : ∀ i j k, le i j = true → le j k = true → le i k = true := by
    simp only [le,decide_eq_true_eq]
    exact fun _ _ _ a b => b.trans a
  have u : ∀ i j, (le i j || le j i) = true := by
    simp only [le,Bool.or_eq_true,decide_eq_true_eq]
    exact fun _ _ => le_total _ _
  exact (List.sorted_mergeSort t u _).imp (fun a => of_decide_eq_true a)

theorem first_large {x : ℕ} (h : 1 < x) : 2 ≤ (word x).headD 0 := by
  have w := word_prod (show 0 < x by omega)
  have v := word_valid x
  generalize word x = L at w v ⊢
  cases L with
  | nil => simp at w; omega
  | cons p L => exact (head_prime v).two_le

theorem key_large {x : ℕ} (h : 4 < x) : 2 ≤ (BulkDP.key x).headD 0 := by
  rw [BulkDP.key,if_neg (by omega)]
  exact first_large (by omega)

theorem past_order {B t : ℕ} {P Q : List ℕ} (e : BulkDP.order B = P ++ t::Q)
    {x : ℕ} (a : x ∈ P) : 1 < x ∧ boundary t < word x := by
  have h := sorted_order B
  have m := BulkDP.order_menu B
  have l := m.unique
  rw [e] at h l
  have u : 1 < x := m.lower _ (by rw [e]; exact List.mem_append.mpr (.inl a))
  refine ⟨u,?_⟩
  unfold boundary
  split
  · have z := first_large u
    cases w : word x with
    | nil => rw [w] at z; contradiction
    | cons _ _ => exact List.lex_lt.mp .nil
  · next v =>
    have j := (List.pairwise_append.mp h).2.2 x a t List.mem_cons_self
    have ht : 2 ≤ (BulkDP.key t).headD 0 := key_large (by omega)
    have hx := ht.trans (head_le j)
    have r : 4 < x := by
      by_contra! y
      rw [BulkDP.key,if_pos y] at hx
      contradiction
    have o : word t ≤ word x := by simpa [BulkDP.key,v,not_le.mpr r,word] using j
    apply lt_of_le_of_ne o
    intro g
    have b := congrArg List.prod g
    rw [word_prod (by omega),word_prod (by omega)] at b
    have z := (List.nodup_append.mp l).2.2 x a
    simp [b] at z

theorem future_order {B t : ℕ} {P Q : List ℕ} (e : BulkDP.order B = P ++ t::Q)
    {j : ℕ} (a : j ∈ t::Q) (h : 4 < j) : word j ≤ boundary t := by
  have s := sorted_order B
  rw [e] at s
  have l : BulkDP.key j ≤ BulkDP.key t := by
    rcases List.mem_cons.mp a with rfl|b
    · exact le_rfl
    · exact (List.pairwise_cons.mp (List.pairwise_append.mp s).2.1).1 _ b
  have z := (key_large h).trans (head_le l)
  have v : 4 < t := by
    by_contra! b
    rw [BulkDP.key,if_pos b] at z
    contradiction
  simpa [BulkDP.key,boundary,not_le.mpr h,not_le.mpr v,word] using l

end GraphCounts.BitLayer.OnePass.Cut
