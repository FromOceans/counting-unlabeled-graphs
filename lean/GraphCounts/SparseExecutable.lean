import GraphCounts.SparseCachedLayout

namespace GraphCounts.BitLayer.Sparse.Fast
open Finset

@[noinline] def evaluate (a : Saved (ℕ → ℕ)) (d n : ℕ) := shortEval a.get (2*d) n

def run (p : Book) (n : ℕ) (r : ℕ → ℕ) :=
  (∑ d ∈ range (n+1), (if d = 0 then 1 else 2^skip d * evaluate (p.data d r) d n) *
    2^(n.choose 2) / 2^(n*d)) / n.factorial

theorem run_eq (B : ℕ → ℕ) (n : ℕ) (r : ℕ → ℕ) :
    run (book B n) n r = recover B n r := by
  unfold run evaluate recover value
  congr 1
  apply sum_congr rfl
  intro d hd
  by_cases u : d = 0
  · simp only [u,↓reduceIte]
  · rw [(book_eq B n).2.2 d (by omega) (Nat.le_of_lt_succ (mem_range.mp hd)) r]

def schedule (p : Book) :=
  (p.plan.orders.sort (· ≤ ·)).map fun N => (N,p.plan.digit N)

theorem requested (B : ℕ → ℕ) (n N j : ℕ) :
    (N,j) ∈ schedule (book B n) ↔ N ∈ (prefixPlan B n).orders ∧ j = select B N := by
  simp only [schedule,(book_eq B n).2.1,List.mem_map,Finset.mem_sort,Prod.mk.injEq]
  constructor
  · rintro ⟨k,h,rfl,rfl⟩
    exact ⟨h,(select_eq B h).symm⟩
  · rintro ⟨h,rfl⟩
    exact ⟨N,h,rfl,(select_eq B h).symm⟩

theorem executable (B : ℕ → ℕ) (n : ℕ) :
    let p := book B n
    (schedule p).length = totalBits B n ∧
    ∀ r : ℕ → ℕ, (∀ q ∈ schedule p, r q.1 = bit (q.1.factorial*a q.1) q.2) →
      run p n r = a n := by
  constructor
  · simp [schedule,(book_eq B n).2.1,exact_total]
  · intro r h
    rw [run_eq]
    apply recover_ok
    intro N hn
    exact h (N,select B N) ((requested _ _ _ _).mpr ⟨hn,rfl⟩)

end GraphCounts.BitLayer.Sparse.Fast
