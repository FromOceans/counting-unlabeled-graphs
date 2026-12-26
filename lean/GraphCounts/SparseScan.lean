import GraphCounts.SparseRow

/-! A schedule is generated without access to the initial guess or the oracle. -/
namespace GraphCounts.BitLayer.Sparse
variable {G I : Type} [AddCommGroup G] [DecidableEq I] {t : ℕ}
  (is : List I) (g : I → G) (f : ℕ → G →+ RingAt t)

def basis : ℕ → I → G
  | 0 => g
  | n+1 => advance is (basis n) (f n)

def request (n : ℕ) : Option (Fin t) :=
  (pick is (basis is g f n) (f n)).map Prod.fst

def reads (n : ℕ) := ∑ i ∈ Finset.range n, cost is (basis is g f i) (f i)

def decode (z : ℕ → RingAt t) (x : G) (reply : ℕ → Fin t → ℕ) : ℕ → G
  | 0 => x
  | n+1 => readRow is (basis is g f n) (f n) (z n) (decode z x reply n) (reply n)

theorem depends (z : ℕ → RingAt t) (x : G) (r s : ℕ → Fin t → ℕ) (n : ℕ)
    (h : ∀ i < n, ∀ j, request is g f i = some j → r i j = s i j) :
    decode is g f z x r n = decode is g f z x s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [decode,decode,ih (fun i lt => h i (by omega))]
    unfold readRow
    cases e : pick is (basis is g f n) (f n) with
    | none => rfl
    | some jp =>
      obtain ⟨j,p⟩ := jp
      simp only
      rw [h n (by omega) j (by simp [request,e])]

theorem nested : Antitone (fun n => span (basis is g f n)) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [basis]
  exact shrinks _ _ _

variable {is} (all : ∀ i, i ∈ is)
include all

theorem scan_card (n : ℕ) :
    Nat.card (span g) = Nat.card (span (basis is g f n)) * 2^reads is g f n := by
  induction n with
  | zero => simp [basis,reads]
  | succ n ih =>
    rw [ih,advance_card all _ (f n),basis,mul_assoc,← pow_add]
    unfold reads
    rw [Finset.sum_range_succ,add_comm (cost _ _ _)]

theorem scan_ok (z : ℕ → RingAt t) {x y : G} (h : y-x ∈ span g) (n : ℕ) :
    y - decode is g f z x (fun i j => bit (f i y + z i).val j.val) n ∈
      span (basis is g f n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [basis,decode]
    exact read_ok all _ _ _ ih

theorem block {a n b : ℕ}
    (h : ∀ i, a ≤ i → i < n → ∀ y ∈ span (basis is g f a), 2^b ∣ (f i y).val) :
    ∀ i, a ≤ i → i < n → ∀ y ∈ span (basis is g f n), 2^(b+1) ∣ (f i y).val := by
  intro i ai lt y hy
  have e := nested is g f (show i+1 ≤ n from lt) hy
  change y ∈ span (basis is g f (i+1)) at e
  rw [basis] at e
  exact clears all _ _ (fun v hv => h i ai lt v (nested is g f ai hv)) y e

end GraphCounts.BitLayer.Sparse
