import GraphCounts.BulkWindow

namespace GraphCounts.BitLayer.Excess
open Sparse Extremal

variable (B : ℕ → ℕ)

def bulkRead (K : Table) (n : ℕ) (o : ℕ → ℕ) :=
  let H := cached (makeTable n (roof B))
  let Z := cached (makeTable n (firstFree B))
  let V := cached (makeTable n (lowerPart B K))
  Extremal.decode (twoMask K H Z V) o n

theorem bulkRead_ok {K : Table} {n : ℕ} {o : ℕ → ℕ}
    (valid : ∀ d ≤ n, ∀ k, 1 ≤ k → k ≤ d → K d k = known B d k)
    (g : ∀ N, Needed (firstFree B) (roof B) n N → o N = Triangle.query N) :
    bulkRead B K n o = a n := by
  apply Extremal.decode_ok
  intro d a i b h t
  have e : Triangle.graphRow d i = Short.reduced d (d+(i+1)) := by
    rw [Triangle.graphRow,Taper.col,show d+1+i = d+(i+1) by omega]
  have v := valid d a (i+1) (Nat.succ_pos _) b
  rw [twoMask,cached_eq _ a b,cached_eq _ a b,cached_eq _ a b,v]
  by_cases l : h < firstFree B d (i+1)
  · rw [if_pos l]
    change bit (lowerPart B K d (i+1)) h = bit (Triangle.graphRow d i) h
    have w : lowerPart B K d (i+1) = lowerPart B (known B) d (i+1) := by
      unfold lowerPart
      rw [v]
    rw [e,w,← low_bit _ l,lower_valid B (Nat.succ_pos _) b,low_bit _ l]
  rw [if_neg l]
  by_cases u : h < roof B d (i+1)
  · rw [if_pos u]
    exact (g _ ⟨d,a,i,b,h,t,le_of_not_gt l,u,rfl⟩).trans (Triangle.graph_agrees d i b h t)
  · rw [if_neg u]
    change liftDigit _ _ (Triangle.graphRow d i % 2^h) = bit _ h
    obtain ⟨R,r,j⟩ := upper_valid B (Nat.succ_pos _) b
    rw [e,j]
    exact lift_ok (r.trans_le (Nat.pow_le_pow_right (by decide) (le_of_not_gt u)))

def bulkRun (n : ℕ) := bulkRead B (cached (makeTable n (known B))) n

theorem bulkRun_ok {n : ℕ} {o : ℕ → ℕ}
    (g : ∀ N, Needed (firstFree B) (roof B) n N → o N = Triangle.query N) :
    bulkRun B n o = a n :=
  bulkRead_ok B (fun _ hd _ _ hk => cached_eq _ hd hk) g

theorem bulk_subset {n N : ℕ} (h : Needed (firstFree B) (roof B) n N) :
    Needed (startAt B) (heightAt B) n N := by
  obtain ⟨d,a,i,b,j,u,v,t,e⟩ := h
  exact ⟨d,a,i,b,j,u,(le_max_left _ _).trans v,t.trans_le (roof_le B _ _),e⟩

theorem no_queries {n : ℕ} (h : ∀ d ≤ n, d ≤ B d + 3) (o : ℕ → ℕ) :
    bulkRun B n o = a n := by
  apply bulkRun_ok
  rintro N ⟨d,a,i,b,j,u,v,t,e⟩
  have := h d a
  rw [roof,if_pos (by omega)] at t
  omega

end GraphCounts.BitLayer.Excess
