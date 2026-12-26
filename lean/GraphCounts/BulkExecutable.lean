import GraphCounts.BulkCached
import Mathlib.Data.Nat.Factors

/-! Process long lengths by decreasing prime-factor words and finish
with lengths four, three and two. Only permutation invariance of the
ordering is needed for correctness. -/
namespace GraphCounts.BitLayer.BulkDP
open Excess

def key (i : ℕ) : List ℕ :=
  if i ≤ 4 then [1,i] else i.primeFactorsList.reverse

def order (B : ℕ) :=
  (List.range' 2 (B+3)).mergeSort (fun i j => decide (key j ≤ key i))

theorem order_menu (B : ℕ) : Menu B (order B) := by
  have p : (order B).Perm (List.range' 2 (B+3)) := List.mergeSort_perm _ _
  constructor
  · exact p.nodup_iff.mpr (List.nodup_range' _)
  · intro i h
    obtain ⟨r,_,e⟩ := List.mem_range'.mp (p.mem_iff.mp h)
    omega
  · intro i h l
    exact p.mem_iff.mpr (List.mem_range'.mpr ⟨i-2,by omega,by omega⟩)

def table (B : ℕ → ℕ) (d k : ℕ) := subtotal (order (B d)) d k (B d)

theorem table_eq (B : ℕ → ℕ) (d k : ℕ) : table B d k = known B d k :=
  subtotal_eq (order_menu _) d k

def run (B : ℕ → ℕ) (n : ℕ) (o : ℕ → ℕ) :=
  bulkRead B (Extremal.cached (Extremal.makeTable n (table B))) n o

theorem run_ok (B : ℕ → ℕ) {n : ℕ} {o : ℕ → ℕ}
    (g : ∀ N, Extremal.Needed (Sparse.firstFree B) (roof B) n N → o N = Triangle.query N) :
    run B n o = a n := by
  apply bulkRead_ok B _ g
  intro d hd k _ hk
  rw [Extremal.cached_eq _ hd hk,table_eq]

end GraphCounts.BitLayer.BulkDP
