import GraphCounts.OrderTransfer

namespace GraphCounts.BitLayer.OnePass
open Finset Mark Decode BulkDP

def clip (s : ℕ) (f : ℕ → ℕ) (j : ℕ) := if j ≤ s then f j else 0
def trim (s : ℕ) (I G : List ℕ) :=
  List.zipWith (fun j x => if j ≤ s then x else 0) I G

theorem trim_map (s : ℕ) (f : ℕ → ℕ) (I : List ℕ) :
    trim s I (I.map f) = I.map (clip s f) := by
  unfold trim
  induction I <;> simp_all [clip]

theorem answer_clip (I : List ℕ) (s : ℕ) (f : ℕ → ℕ) :
    answer I s (clip s f) = answer I s f := by
  apply sum_congr rfl
  intro R hr
  have e : R.toList.map (clip s f) = R.toList.map f := by
    apply List.map_congr_left
    intro j hj
    exact if_pos ((Multiset.le_sum_of_mem (Multiset.mem_toList.mp hj)).trans_eq
      (member.mp hr).2.1)
  simp only [cost,field,e]

def solve : List ℕ → ℕ → List ℕ → ℕ
  | [],s,_ => if s = 0 then 1 else 0
  | i::I,s,G =>
    ∑ r ∈ range (s/i+1), factor s i r * 2^(U i r + r*G.headD 0) *
      solve I (s-i*r) (trim (s-i*r) I (jump i r I G.tail))

theorem solve_ok {I : List ℕ} (n : I.Nodup) (p : ∀ i ∈ I, 0 < i)
    (s : ℕ) (f : ℕ → ℕ) : solve I s (I.map f) = answer I s f := by
  induction I generalizing s f with
  | nil => rw [solve,answer_nil]
  | cons i I ih =>
    obtain ⟨u,v⟩ := List.nodup_cons.mp n
    obtain ⟨a,t⟩ := List.forall_mem_cons.mp p
    rw [solve,recurrence a u]
    apply sum_congr rfl
    intro r _
    simp only [List.map_cons,List.headD_cons,List.tail_cons,jump_map,trim_map,
      ih v t,answer_clip,BulkDP.coeff]

def order (n : ℕ) := BulkDP.order n ++ [1]

theorem solve_all (n : ℕ) :
    solve (order n) n ((order n).map (fun _ => 0)) = n.factorial * a n := by
  have m := order_menu n
  have b : 1 ∉ BulkDP.order n := fun h => by have := m.lower _ h; omega
  have l : (order n).Nodup := by
    simp [order,List.nodup_append,m.unique]
    exact fun _ hx e => b (e ▸ hx)
  have p : ∀ x ∈ order n, 0 < x := by
    intro x hx
    rcases List.mem_append.mp hx with h|h
    · have := m.lower _ h
      omega
    · simp at h; omega
  rw [solve_ok l p]
  apply all_shapes
  intro x h t
  by_cases e : x = 1
  · simp [order,e]
  · exact List.mem_append.mpr (.inl (m.covers _ (by omega) (by omega)))

end GraphCounts.BitLayer.OnePass
