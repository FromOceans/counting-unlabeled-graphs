import GraphCounts.PrimeRankLower

/-! A continuation only needs coordinates of lengths that fit.
The factorial and the internal energy of the history are row scalars. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Decode
noncomputable section

def readAt (q : OnePass.Key) (j : ℕ) : ℕ := (q.2.2[q.1.idxOf j]?).getD 0

def residual (q : OnePass.Key) (K : List ℕ) : ℚ :=
  if K.sum = q.2.1 then
    2^(energy K + (K.map (readAt q)).sum) / (z K : ℚ)
  else 0

def price (n : ℕ) (L : List ℕ) : ℚ :=
  (n.factorial : ℚ)*2^energy L / z L

theorem reads_live {n j : ℕ} {J L : List ℕ} (h : j ∈ J) (u : j ≤ n-L.sum) :
    readAt (J,state n J L) j = F j L := by
  simp [readAt,state,vector,trim_map,List.getElem?_map,List.getElem?_idxOf h,clip,u]

theorem cut_disjoint {n : ℕ} {P J : List ℕ} (e : OnePass.order n = P ++ J) :
    ∀ x ∈ P, x ∉ J := by
  have m := BulkDP.order_menu n
  have b : 1 ∉ BulkDP.order n := fun h => by have := m.lower _ h; omega
  have l : (OnePass.order n).Nodup := by
    simp [OnePass.order,List.nodup_append,m.unique]
    exact fun _ hx z => b (z ▸ hx)
  rw [e] at l
  exact fun x hx h => (List.nodup_append.mp l).2.2 x hx x h rfl

theorem tensor_split {n : ℕ} {P J L K : List ℕ} (e : OnePass.order n = P ++ J)
    (b : L.sum ≤ n) (u : ∀ x ∈ L, x ∈ P) (v : ∀ x ∈ K, x ∈ J) :
    tensor n L K = price n L * residual (J,state n J L) K := by
  have d : ∀ x ∈ L, x ∉ K := fun x hx h => cut_disjoint e x (u x hx) (v x h)
  have t : (L++K).sum = n ↔ K.sum = n-L.sum := by rw [List.sum_append]; omega
  simp only [tensor,t,price,residual,show (state n J L).1 = n-L.sum from rfl]
  split
  next h =>
    have a : (K.map (readAt (J,state n J L))).sum = G L K := by
      rw [G_symm]
      apply congrArg List.sum
      apply List.map_congr_left
      exact fun j hj => reads_live (v j hj) ((List.le_sum_of_mem hj).trans_eq h)
    rw [a,energy_join,z_append d]
    simp only [pow_add,div_eq_mul_inv,Nat.cast_mul,mul_inv]
    ring
  · simp

end
end GraphCounts.BitLayer.OnePass.Cut
