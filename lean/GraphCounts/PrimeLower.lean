import GraphCounts.PrimeWitness
import GraphCounts.OrderComplete

/-! A concrete cardinal lower bound on the exact and modular traversals. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset

theorem cache_lower (n m : ℕ) {p : ℕ} (g : Nat.Prime p) (v : 5 ≤ p) :
    (smoothBags n p (p+1)).card ≤ (evaluate n m).2.size := by
  obtain ⟨P,J,e,u,l,a⟩ := threshold n g v
  rw [← Std.HashMap.length_keys,← List.toFinset_card_of_nodup Std.HashMap.nodup_keys]
  apply card_le_card_of_injOn (fun R => (J,state n J (witness p R)))
  · intro R h
    exact List.mem_toFinset.mpr (Std.HashMap.mem_keys.mpr ((cache_iff _ _ _).mpr
      (witness_reach e u l h)))
  · intro R h T k z
    exact witness_inj g a h k (congrArg Prod.snd z)

theorem calls_independent (n m r : ℕ) : calls n m = calls n r := by
  rw [calls_eq,calls_eq,keys_independent n m r]

theorem calls_lower (n m : ℕ) {p : ℕ} (g : Nat.Prime p) (v : 5 ≤ p) :
    1 + (smoothBags n p (p+1)).card ≤ calls n m := by
  rw [calls_eq]
  apply Nat.add_le_add_left
  apply (cache_lower n m g v).trans
  rw [← Std.HashMap.length_keys,← List.toFinset_card_of_nodup Std.HashMap.nodup_keys]
  exact (card_eq_sum_ones _).trans_le (sum_le_sum fun _ _ => Nat.succ_pos _)

end GraphCounts.BitLayer.OnePass.Cut
