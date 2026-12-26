import GraphCounts.CompactStages
import GraphCounts.TrianglePacking

/-! End-to-end executable decoder. Its input is a dense word in the
same ticket order as the triangular decoder, at new physical orders. -/
namespace GraphCounts.BitLayer.Compact
open Finset Taper Triangle

def repliesAt (d : ℕ) (o : ℕ → ℕ) :=
  let starts := rowOf d (first d)
  fun i h => o (atIdx starts i + (h-zeros d i))

def Correct (n : ℕ) (o : ℕ → ℕ) :=
  ∀ q : Ticket (n+1), o (number q) = query (address q)

theorem reports {n d : ℕ} {o : ℕ → ℕ} (g : Correct n o) (l : d ≤ n)
    (R : Block) (m : Placed R) (e : R.d = d) :
    R.Reports (value d) (repliesAt d o) := by
  subst d
  intro i h c
  have a := m.live c
  have b := c.2.1.trans_le R.fit
  have u : h-zeros R.d i < width R.d i := by unfold width; unfold active at a; omega
  let q : Ticket (n+1) :=
    ⟨⟨R.d,Nat.lt_succ_of_le l⟩,⟨i,b⟩,⟨_,u⟩⟩
  have f : Triangle.level q = h := Nat.add_sub_of_le a.1
  have p : blockOf q = R := by
    have t : ∀ (k : ℕ) (w : active R.d i k), k = h → run b w = R := by
      rintro _ w rfl
      exact m.canonical c
    exact t _ (valid q) f
  have z := g q
  rw [read,address,position,p,f] at z
  have r : (number q).val = rank R.d i h := congrArg (rank R.d i) f
  rw [r] at z
  unfold repliesAt
  rw [read_row _ b]
  exact z

def rowValue (o : ℕ → ℕ) (n d : ℕ) :=
  if d = 0 then 1 else
    2^(skip d-pad d)*evaluate d n (atIdx (row d (repliesAt d o)))

def decode (o : ℕ → ℕ) (n : ℕ) :=
  (∑ d ∈ range (n+1), rowValue o n d * 2^(n.choose 2) / 2^(n*d)) / n.factorial

theorem layer_ok {o : ℕ → ℕ} {n d : ℕ} (g : Correct n o) (l : d ≤ n) :
    rowValue o n d = normalized n d := by
  by_cases u : d = 0
  · subst d
    rw [rowValue,if_pos rfl,normalized_zero]
    have lo := count_lower 0
    have hi := count_upper 0
    simp at lo hi
    omega
  rw [rowValue,if_neg u,Taper.scale _ _ (by omega),evaluate,evaluate]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [row_ok (x := value d) (bounded (fits_graph d)) (reports g l) _ (mem_range.mp hi)]

theorem decode_ok {o : ℕ → ℕ} {n : ℕ} (h : Correct n o) :
    decode o n = a n := by
  have e : (∑ d ∈ range (n+1), rowValue o n d * 2^(n.choose 2) / 2^(n*d)) =
      n.factorial * a n := by
    rw [grouped]
    apply sum_congr rfl
    intro d hd
    rw [layer_ok h (Nat.le_of_lt_succ (mem_range.mp hd)),scale_normalized,
      Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  rw [decode,e,Nat.mul_div_cancel_left _ (Nat.factorial_pos _)]

def fromAnswers (n : ℕ) (v : Fin (total (n+1)) → Bool) :=
  decode (fun i => if h : i < total (n+1) then (v ⟨i,h⟩).toNat else 0) n

theorem compact_recovery (n : ℕ) (v : Fin (total (n+1)) → Bool)
    (h : ∀ q : Ticket (n+1), (v (number q)).toNat = query (address q)) :
    fromAnswers n v = a n := by
  apply decode_ok
  intro q
  dsimp only
  rw [dif_pos (number q).isLt]
  exact h q

end GraphCounts.BitLayer.Compact
