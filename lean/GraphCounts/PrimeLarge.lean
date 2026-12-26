import GraphCounts.PrimeSketch

namespace GraphCounts.BitLayer.OnePass.Cut
open Decode

def large (X : ℕ) (L : List ℕ) := L.filter (fun i => decide (X < i))
def small (X : ℕ) (L : List ℕ) := L.filter (fun i => decide (i ≤ X))
def bigKey (X n : ℕ) (L : List ℕ) : Fin (n/(X+1)) → Option (Fin (n+1)) :=
  fun i => (large X L)[i.val]?.map (fun j => ⟨min n j,by omega⟩)

variable {n X : ℕ} {L R : List ℕ}

theorem split_query (X j : ℕ) (L : List ℕ) :
    F j L = F j (large X L) + F j (small X L) := by
  unfold F large small
  induction L with
  | nil => simp
  | cons i L ih =>
    by_cases h : X < i
    · simp only [List.filter_cons,decide_eq_true_eq,h,not_le.mpr h,↓reduceIte,
        List.map_cons,List.sum_cons,ih,add_assoc]
    · simp only [List.filter_cons,decide_eq_true_eq,h,le_of_not_gt h,↓reduceIte,
        List.map_cons,List.sum_cons,ih]
      omega

theorem large_length (X : ℕ) (h : L.sum ≤ n) : (large X L).length ≤ n/(X+1) := by
  apply (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr
  have l : (large X L).sum ≤ n :=
    (List.filter_sublist.sum_le_sum (fun _ _ => Nat.zero_le _)).trans h
  apply le_trans _ l
  apply Excess.sum_floor
  intro x hx
  exact of_decide_eq_true (List.mem_filter.mp hx).2

theorem get_large (X : ℕ) (h : L.sum ≤ n) (i : Fin (n/(X+1))) :
    ((bigKey X n L) i).map Fin.val = (large X L)[i.val]? := by
  rw [bigKey,Option.map_map]
  cases e : (large X L)[i.val]? with
  | none => rfl
  | some y =>
    obtain ⟨t,rfl⟩ := List.getElem?_eq_some_iff.mp e
    have p : (large X L)[i.val] ≤ n :=
      (List.le_sum_of_mem (List.getElem_mem t)).trans
        ((List.filter_sublist.sum_le_sum (fun _ _ => Nat.zero_le _)).trans h)
    simp [min_eq_right p]

theorem big_eq (h : L.sum ≤ n) (g : R.sum ≤ n) (e : bigKey X n L = bigKey X n R) :
    large X L = large X R := by
  apply List.ext_getElem?
  intro i
  by_cases t : i < n/(X+1)
  · exact (get_large X h ⟨i,t⟩).symm.trans ((congrArg (Option.map Fin.val)
      (congrFun e ⟨i,t⟩)).trans (get_large X g ⟨i,t⟩))
  · rw [List.getElem?_eq_none ((large_length X h).trans (le_of_not_gt t)),
      List.getElem?_eq_none ((large_length X g).trans (le_of_not_gt t))]

end GraphCounts.BitLayer.OnePass.Cut
