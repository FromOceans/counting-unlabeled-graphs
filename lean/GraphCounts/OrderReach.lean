import GraphCounts.PrimeStates

/-! A witness for a stored key records cycles already chosen.
Cells clipped at the parent cannot become active at a child. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Decode BulkDP

def Reach (n : ℕ) (q : OnePass.Key) :=
  q.1 ≠ [] ∧ ∃ P L : List ℕ, OnePass.order n = P ++ q.1 ∧ L.sum ≤ n ∧
    (∀ i ∈ L, i ∈ P) ∧ q.2 = state n q.1 L

def Legal (n : ℕ) (M : Cache) := ∀ q ∈ M, Reach n q

theorem step_trim (s i r : ℕ) (I L : List ℕ) :
    trim (s-i*r) I (jump i r I (trim s (i::I) (vector (i::I) L)).tail) =
    trim (s-i*r) I (vector I (List.replicate r i ++ L)) := by
  rw [vector,trim_map,List.map_cons,List.tail_cons,jump_map,trim_map,vector,trim_map]
  apply List.map_congr_left
  intro j _
  by_cases h : j ≤ s-i*r
  · have a : j ≤ s := by omega
    simp [clip,h,a,update,F,Nat.gcd_comm i j,add_comm]
  · simp [clip,h]

theorem remember_legal {n : ℕ} {q : OnePass.Key} {f : Job} (hq : Reach n q)
    (hf : ∀ M, Legal n M → Legal n (f M).2) (M : Cache) (h : Legal n M) :
    Legal n (remember q f M).2 := by
  rw [remember]
  split
  · exact h
  · intro p hp
    rcases Std.HashMap.mem_insert.mp hp with e|e
    · exact (beq_iff_eq.mp e) ▸ hq
    · exact hf M h _ e

theorem sum_legal {n m k : ℕ} {f : ℕ → Job}
    (hf : ∀ r < k, ∀ M, Legal n M → Legal n (f r M).2) (M : Cache) (h : Legal n M) :
    Legal n (sumJobs m f k M).2 := by
  induction k with
  | zero => simpa [sumJobs] using h
  | succ k ih =>
    rw [sumJobs]
    exact hf k (by omega) _ (ih (fun r hr => hf r (by omega)))

theorem visit_legal (n m : ℕ) (J P L : List ℕ) (e : OnePass.order n = P ++ J)
    (b : L.sum ≤ n) (a : ∀ i ∈ L, i ∈ P) (M : Cache) (h : Legal n M) :
    Legal n (visit m J (n-L.sum) (trim (n-L.sum) J (vector J L)) M).2 := by
  induction J generalizing P L M with
  | nil => simpa [visit] using h
  | cons i I ih =>
    rw [visit]
    apply remember_legal ⟨List.cons_ne_nil _ _,P,L,e,b,a,rfl⟩ _ M h
    intro D hd
    apply sum_legal _ D hd
    intro r hr N hN
    have t : r*i ≤ n-L.sum :=
      (Nat.mul_le_mul_right i (Nat.le_of_lt_succ hr)).trans (Nat.div_mul_le_self _ _)
    have d : n-L.sum-i*r = n-(List.replicate r i ++ L).sum := by
      rw [List.sum_append,List.sum_replicate_nat,Nat.mul_comm i r]
      omega
    dsimp only
    rw [step_trim,d]
    apply ih (P++[i]) _ _ _ _ N hN
    · simpa using e
    · rw [List.sum_append,List.sum_replicate_nat]
      omega
    · intro x hx
      rcases List.mem_append.mp hx with u|u
      · have v := (List.mem_replicate.mp u).2
        simp [v]
      · exact List.mem_append.mpr (.inl (a x u))

theorem evaluate_legal (n m : ℕ) : Legal n (evaluate n m).2 := by
  have e : trim n (OnePass.order n) (vector (OnePass.order n) []) =
      (OnePass.order n).map (fun _ => 0) := by
    rw [vector,trim_map]
    apply List.map_congr_left
    simp [clip,F]
  rw [evaluate,← e]
  exact visit_legal n m _ [] [] (by simp) (by simp) (by simp) ∅
    (fun _ h => (Std.HashMap.not_mem_empty h).elim)

end GraphCounts.BitLayer.OnePass.Cut
