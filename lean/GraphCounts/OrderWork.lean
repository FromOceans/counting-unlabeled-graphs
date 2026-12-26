import GraphCounts.OrderCharge

namespace GraphCounts.BitLayer.OnePass.Cut
open Finset

def work (w : Price) (n m : ℕ) :=
  charge w m (OnePass.order n) n ((OnePass.order n).map (fun _ => 0)) ∅

theorem work_eq (w : Price) (n m : ℕ) :
    work w n m = ledger w (evaluate n m).2 := by
  have h := (visit_account w m (OnePass.order n) n
    ((OnePass.order n).map (fun _ => 0)) ∅).1
  have z : ledger w ∅ = 0 := by simp [ledger]
  rw [z,zero_add] at h
  exact h.symm

theorem expansions (n m : ℕ) : work (fun _ => 1) n m = (evaluate n m).2.size := by
  rw [work_eq,ledger,sum_const,nsmul_eq_mul,mul_one,
    List.toFinset_card_of_nodup Std.HashMap.nodup_keys,Std.HashMap.length_keys]
  rfl

def arity (q : OnePass.Key) := q.2.1 / q.1.headD 1 + 1

/-- One initial call and one call for each multiplicity tried on a miss.
This includes cache hits and calls with empty suffix. -/
def calls (n m : ℕ) := 1 + work arity n m

theorem calls_eq (n m : ℕ) :
    calls n m = 1 + ∑ q ∈ (evaluate n m).2.keys.toFinset, arity q := by
  rw [calls,work_eq,ledger]

theorem calls_size (n m : ℕ) : calls n m ≤ 1 + (evaluate n m).2.size * (n+1) := by
  rw [calls_eq]
  apply Nat.add_le_add_left
  have h (q : OnePass.Key) (hq : q ∈ (evaluate n m).2.keys.toFinset) : arity q ≤ n+1 := by
    obtain ⟨_,_,L,_,_,_,e⟩ := evaluate_legal n m q
      (Std.HashMap.mem_keys.mp (List.mem_toFinset.mp hq))
    rw [arity,e,state]
    exact Nat.succ_le_succ ((Nat.div_le_self _ _).trans (Nat.sub_le _ _))
  have t := sum_le_card_nsmul _ arity _ h
  rw [nsmul_eq_mul,List.toFinset_card_of_nodup Std.HashMap.nodup_keys,
    Std.HashMap.length_keys] at t
  exact t

theorem calls_bound (n m X : ℕ) :
    calls n m ≤ 1 + ((n+3)*widthBound n X + (n+1)^2) * (n+1) :=
  (calls_size n m).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (cache_size n m X)) _)

end GraphCounts.BitLayer.OnePass.Cut
