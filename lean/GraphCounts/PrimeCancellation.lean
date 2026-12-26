import GraphCounts.PrimeFourSlices

/-! Quantitative cancellation is unavoidable at the minimal signed
approximation rank. The witness contains only fixed points. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


def contributions {n : ℕ} (f : Fin n → ℕ → ℕ → ℚ) (L : List ℕ) :=
  ∑ j, |localProd f (Icc 1 n) L j|

variable {n k : ℕ} {ε : ℚ} {f : Fin n → ℕ → ℕ → ℚ}

theorem cancellation_at (a : 0 < k) (b : 8*k ≤ n)
    (p : 0 ≤ ε) (t : 16*(n:ℚ)^3*ε ≤ 1) (h : TestsWithin n ε f) :
    let L := List.replicate (n-8*k) 1
    |productValue f n L| ≤ ε ∧
    1 ≤ 2 * contributions f L * (6*(n:ℚ)^3*ε)^k := by
  let L := List.replicate (n-8*k) 1
  have v : 4 ≤ n := by omega
  let o : Fin n := ⟨0,by omega⟩
  let i : Fin n := ⟨8*k-1,by omega⟩
  have oz : rowWeight o = 0 := by simp [o,rowWeight]
  have ir : rowWeight i = 8*k := by unfold rowWeight i; dsimp only; split <;> omega
  have r : probe i o 0 = L := by
    simp [probe,omitFour,ir,oz,oneRow,L,o]
  have m := h L (r ▸ probe_menu v i o 0)
  have l : n ≠ L.sum := by simp only [L,List.sum_replicate_nat,mul_one]; omega
  rw [if_neg l,sub_zero] at m
  refine ⟨m,?_⟩
  obtain ⟨u,w⟩ := four_close v h
  have z := pencil_cost (four_factor v f 0) (four_factor v f 1) u w p t oz ir
  have y (j : Fin n) : leftTable f i j * f j 4 0 * rightTable f j o =
      localProd f (Icc 1 n) L j := by rw [← probe_factor v,r]
  simpa only [y,contributions] using z

theorem cancellation (v : 8 ≤ n) (p : 0 < ε) (t : 16*(n:ℚ)^3*ε ≤ 1)
    (h : TestsWithin n ε f) :
    let L := List.replicate (n%8) 1
    |productValue f n L| ≤ ε ∧
    1 / (2*(6*(n:ℚ)^3*ε)^(n/8)) ≤ contributions f L := by
  have a := cancellation_at (Nat.div_pos v (by decide)) (Nat.mul_div_le n 8) p.le t h
  rw [← Nat.mod_eq_sub_mul_div] at a
  refine ⟨a.1,?_⟩
  have : 0 < n := by omega
  rw [div_le_iff₀ (by positivity)]
  exact a.2.trans_eq (by ring)

end
end GraphCounts.BitLayer.OnePass.Cut
