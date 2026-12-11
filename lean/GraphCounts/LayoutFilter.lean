import GraphCounts.MatrixPartition

/-! A numerical filter discharging the layout premise of the bounded target sum. -/
namespace GraphCounts.Decode.Row
open Finset Mark
variable {k t m r : ℕ} {d : Layout k t}

structure Scheme (d : Layout k t) (m r : ℕ) where
  hm : m ≤ r
  schema : Fin t → Finset ℕ
  left : ℕ → Fin k
  right : ℕ → Fin k
  cut : Fin k → ℕ
  auxiliary : ∀ i ∈ d.groups none, d.aux i = (initialPrimes (cut i)).val
  contains : ∀ j (x : ℕ → Fin m), code (labelAt hm) (schema j) x ∈ d.rows j

namespace Scheme
variable (s : Scheme d m r)

def checkBlock (n : Fin k → ℕ) (u : Target k) (j : Fin t) : Bool :=
  let S := s.schema j
  let C := d.groups (some j)
  decide ((∀ a ∈ S, prefixTest n u (s.left a) (searchBand r m a).1 = true ∧
      prefixTest n u (s.right a) (searchBand r m a).2 = true) ∧
    (∀ i ∈ C, radius m (u.cycles i) S.card ≤ r ∧ rowTest n u m r S i s.left s.right = true) ∧
    (∑ i ∈ C, u.cycles i = (d.rows j).card) ∧
    ∀ i ∈ C, ∀ l ∈ C, 2*(S.card+1)*(u.cycles i*u.cycles l+1) ≤ denominator r ∧
      u.matrix i l / floorProduct (fun a => (searchBand r m a).1) S =
        if i = l then u.cycles i else 0)

def check (n : Fin k → ℕ) (u : Target k) : Bool :=
  decide ((∀ i ∈ d.groups none, prefixTest n u i (s.cut i) = true) ∧
    ∀ j, s.checkBlock n u j = true)

variable [NeZero m]

theorem valid {n : Fin k → ℕ} {u : Target k} (h : s.check n u = true)
    (R : Fin k → Shape) (hR : R ∈ u.families n) : d.Valid R := by
  simp only [check,checkBlock,decide_eq_true_eq] at h
  constructor
  · intro i hi
    have hp := (prefix_iff n u hR i _).mp (h.1 i hi)
    rw [s.auxiliary i hi]
    simpa [lists] using Multiset.coe_eq_coe.mpr hp
  · intro j
    obtain ⟨pref,cells,total,pairs⟩ := h.2 j
    apply block_partition s.hm (s.schema j) _ _ hR (s.contains j) _ total
      (fun i hi l hl => (pairs i hi l hl).1) (fun i hi l hl => (pairs i hi l hl).2)
    intro i hi
    obtain ⟨hr,ht⟩ := cells i hi
    exact (rowTest_iff n u hR _ i s.left s.right hr
      (fun a ha => (pref a ha).1) (fun a ha => (pref a ha).2)).mp ht

theorem count_checked (bound : ℕ) (extra : (Fin k → ℕ) → Target k → Bool)
    (v : ↥(menuQueries (fun b : Accepted (fun n u => s.check n u && extra n u) bound =>
      sizes b.val)) → ℕ) (hv : ∀ q, v q = a q.val) :
    d.countMenu (fun b : Accepted (fun n u => s.check n u && extra n u) bound =>
      sizes b.val) (fun b => target b.val) v =
      Nat.card {g : d.Assignment // ∃ n u, (∀ i, n i ≤ bound) ∧
        (s.check n u && extra n u) = true ∧ d.Fits n u g} := by
  exact d.count_box (fun n u => s.check n u && extra n u) bound
    (fun b => s.valid (Bool.and_eq_true_iff.mp b.property).1) v hv

end Scheme
end GraphCounts.Decode.Row
