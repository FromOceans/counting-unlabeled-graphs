import GraphCounts.Separation

/-! Upper-triangular matrix cells, including the diagonal, indexed by
the factors that survive deletion of both endpoint tags. -/
namespace GraphCounts.Decode
open Finset
variable {k B n : ℕ} {p : ℕ → ℕ}

abbrev Cell (k : ℕ) := {ij : Fin k × Fin k // ij.1 ≤ ij.2}

def retained (a : Cell k) := ((range k).erase a.val.1.val).erase a.val.2.val

theorem retained_sub (a : Cell k) : retained a ⊆ range k :=
  (erase_subset _ _).trans (erase_subset _ _)

theorem missing (a : Cell k) (i : Fin k) :
    i.val ∉ retained a ↔ i = a.val.1 ∨ i = a.val.2 := by
  simp [retained,mem_erase,mem_range,i.isLt,Fin.ext_iff]
  tauto

theorem retained_inj : Function.Injective (retained (k := k)) := by
  intro a b he
  have h (i : Fin k) : (i = a.val.1 ∨ i = a.val.2) ↔
      (i = b.val.1 ∨ i = b.val.2) := by rw [← missing,← missing,he]
  have ha := (h a.val.1).mp (Or.inl rfl)
  have hb := (h a.val.2).mp (Or.inr rfl)
  have hc := (h b.val.1).mpr (Or.inl rfl)
  have hd := (h b.val.2).mpr (Or.inr rfl)
  have := a.property
  have := b.property
  exact Subtype.ext (Prod.ext (by omega) (by omega))

theorem G_bound (L R : List ℕ) (hl : ∀ x ∈ L, 0 < x) (hr : ∀ y ∈ R, 0 < y) :
    G L R ≤ L.sum * R.sum := by
  induction L with
  | nil => simp [G]
  | cons x L ih =>
    obtain ⟨hx,ht⟩ := List.forall_mem_cons.mp hl
    change F x R + G L R ≤ _
    rw [List.sum_cons,add_mul]
    exact Nat.add_le_add ((F_bounds x R hx hr).2.trans (Nat.le_mul_of_pos_left _ hx)) (ih ht)

def cellDigit (L : Fin k → List ℕ) (a : Cell k) :=
  (if a.val.1 = a.val.2 then 1 else 2) * G (L a.val.1) (L a.val.2)

theorem digit_bound (L : Fin k → List ℕ) (hp : ∀ i, ∀ x ∈ L i, 0 < x)
    (hs : ∀ i, (L i).sum ≤ n) (a : Cell k) : cellDigit L a ≤ 2*n^2 := by
  unfold cellDigit
  rw [sq]
  exact Nat.mul_le_mul (by split <;> decide)
    ((G_bound _ _ (hp _) (hp _)).trans (Nat.mul_le_mul (hs _) (hs _)))

def orderCells (xs : List (Cell k)) :=
  xs.mergeSort (fun a b => decide (exponent (retained b) ≤ exponent (retained a)))

def cellWeight (p : ℕ → ℕ) (a : Cell k) := tagProduct p (retained a)
def cellPair (p : ℕ → ℕ) (L : Fin k → List ℕ) (a : Cell k) := (cellWeight p a,cellDigit L a)

theorem cell_separation (w : TagWindow p k B (2*n^2)) (L : Fin k → List ℕ)
    (hp : ∀ i, ∀ x ∈ L i, 0 < x) (hs : ∀ i, (L i).sum ≤ n)
    (xs : List (Cell k)) (hn : xs.Nodup) :
    separated (2*n^2) ((orderCells xs).map (cellPair p L)) := by
  have ho := List.sorted_mergeSort (le := fun a b : Cell k =>
    decide (exponent (retained b) ≤ exponent (retained a)))
    (by simp only [decide_eq_true_eq]; intros; omega)
    (by simp only [Bool.or_eq_true,decide_eq_true_eq]; intros; omega) xs
  have hu : (orderCells xs).Nodup := (List.mergeSort_perm _ _).nodup_iff.mpr hn
  have ht : (orderCells xs).Pairwise (fun a b => exponent (retained b) < exponent (retained a)) := by
    apply ((List.nodup_iff_pairwise_ne.mp hu).and ho).imp
    intro a b h
    exact lt_of_le_of_ne (of_decide_eq_true h.2) (fun e => h.1
      (retained_inj (exponent_unique (retained_sub a) (retained_sub b) e.symm)))
  clear ho hu hn
  generalize orderCells xs = ys at ht ⊢
  induction ys with
  | nil => trivial
  | cons a ys ih =>
    obtain ⟨ha,hy⟩ := List.pairwise_cons.mp ht
    have hb : 0 < B := lt_of_lt_of_le (by positivity) w.gap
    refine ⟨lt_of_lt_of_le (by positivity) (product_bounds w (retained_sub a)).1,
      digit_bound L hp hs a,?_,ih hy⟩
    intro q hq
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hq
    exact tag_gap w (retained_sub a) (retained_sub b) (ha b hb)

theorem cells_decode (w : TagWindow p k B (2*n^2)) (L : Fin k → List ℕ)
    (hp : ∀ i, ∀ x ∈ L i, 0 < x) (hs : ∀ i, (L i).sum ≤ n)
    (xs : List (Cell k)) (hn : xs.Nodup) :
    readWeights ((orderCells xs).map (cellWeight p)) (weighted (xs.map (cellPair p L))) =
      (orderCells xs).map (cellDigit L) := by
  have he (ys : List (Cell k)) : weighted (ys.map (cellPair p L)) =
      (ys.map (fun a => cellWeight p a * cellDigit L a)).sum := by
    induction ys with
    | nil => rfl
    | cons a ys ih => simp [cellPair,weighted] at ih ⊢; exact ih
  have perm : (orderCells xs).Perm xs := List.mergeSort_perm _ _
  rw [he,← (perm.map (fun a => cellWeight p a * cellDigit L a)).sum_eq,← he]
  simpa [List.map_map,Function.comp_def,cellPair] using
    greedy_correct _ (cell_separation w L hp hs xs hn)

/-- Equal packed values on the complete upper triangle determine every
gcd sum, including the lower triangle by symmetry. -/
theorem matrix_unique (w : TagWindow p k B (2*n^2)) (L R : Fin k → List ℕ)
    (hl : ∀ i, ∀ x ∈ L i, 0 < x) (hr : ∀ i, ∀ x ∈ R i, 0 < x)
    (sl : ∀ i, (L i).sum ≤ n) (sr : ∀ i, (R i).sum ≤ n)
    (xs : List (Cell k)) (hn : xs.Nodup) (all : ∀ a, a ∈ xs)
    (he : weighted (xs.map (cellPair p L)) = weighted (xs.map (cellPair p R))) :
    ∀ i j, G (L i) (L j) = G (R i) (R j) := by
  have hm := cells_decode w L hl sl xs hn
  rw [he,cells_decode w R hr sr xs hn] at hm
  have perm : (orderCells xs).Perm xs := List.mergeSort_perm _ _
  have upper (i j : Fin k) (h : i ≤ j) : G (L i) (L j) = G (R i) (R j) := by
    let a : Cell k := ⟨(i,j),h⟩
    have hd := List.map_inj_left.mp hm.symm a (perm.mem_iff.mpr (all a))
    unfold cellDigit at hd
    exact Nat.mul_left_cancel (by split <;> decide : 0 < if i = j then 1 else 2) hd
  intro i j
  rcases le_total i j with h|h
  · exact upper i j h
  · rw [G_symm,G_symm (R i),upper j i h]

end GraphCounts.Decode
