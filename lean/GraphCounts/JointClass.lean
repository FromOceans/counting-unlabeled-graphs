import GraphCounts.MergeCount

/-! A single normalization for any finite family of tuples with prescribed
group sizes and cycle counts. The merged image is counted without repetitions. -/
namespace GraphCounts.Decode
open Finset Mark
noncomputable section
variable {k : ℕ} {p : ℕ → ℕ} {n c : Fin k → ℕ}

def lists (R : Fin k → Shape) (i : Fin k) := (R i).toList
def mergeShape (p : ℕ → ℕ) (is : List (Fin k)) (R : Fin k → Shape) : Shape :=
  combined p (lists R) is

def mergedSize (p : ℕ → ℕ) (n : Fin k → ℕ) (is : List (Fin k)) :=
  (is.map (fun i => groupScale p i * n i)).sum

def normalization (p : ℕ → ℕ) (n c : Fin k → ℕ) (is : List (Fin k)) :=
  (is.map (fun i => (n i).factorial * groupScale p i ^ c i)).prod

theorem merged_size (R : Fin k → Shape) (h : ∀ i, (R i).sum = n i)
    (p : ℕ → ℕ) (is : List (Fin k)) :
    (combined p (lists R) is).sum = mergedSize p n is := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    change (dilate (groupScale p i) (R i).toList ++ combined p (lists R) is).sum =
      groupScale p i * n i + mergedSize p n is
    have he := stretch_sum (groupScale p i) (R i)
    rw [stretch,Multiset.sum_coe,h] at he
    rw [List.sum_append,he,ih]

theorem merge_inj {R T : Fin k → Shape} (hr : GroupTags p (lists R))
    (ht : GroupTags p (lists T)) (is : List (Fin k)) (hn : is.Nodup)
    (ha : ∀ i, i ∈ is) (he : mergeShape p is R = mergeShape p is T) : R = T := by
  funext i
  have hh := combined_injective hr ht is hn (Multiset.coe_eq_coe.mp he) i (ha i)
  simpa [lists] using Multiset.coe_eq_coe.mpr hh

theorem joint_normalization (s : Finset (Fin k → Shape)) (is : List (Fin k))
    (hn : is.Nodup) (ha : ∀ i, i ∈ is)
    (tags : ∀ R ∈ s, GroupTags p (lists R))
    (sizes : ∀ R ∈ s, ∀ i, R i ∈ types (n i) (c i)) :
    (∑ M ∈ s.image (mergeShape p is), number M) * normalization p n c is /
      (mergedSize p n is).factorial =
      ∑ R ∈ s, (is.map (fun i => number (R i))).prod := by
  apply Nat.div_eq_of_eq_mul_right (Nat.factorial_pos _)
  rw [sum_image (fun R hR T hT he => merge_inj (tags R hR) (tags T hT) is hn ha he),
    sum_mul,mul_sum]
  apply sum_congr rfl
  intro R hR
  have hs (i) := (mem_types.mp (sizes R hR i)).2.1
  have hc (i) := (mem_types.mp (sizes R hR i)).2.2
  have he := tuple_cross (tags R hR) is hn
  rw [merged_size R hs] at he
  simpa only [lists,Multiset.sum_toList,Multiset.length_toList,Multiset.coe_toList,
    hs,hc,mergeShape,normalization] using he

end
end GraphCounts.Decode
