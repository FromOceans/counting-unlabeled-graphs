import GraphCounts.SlidingPascal

/-! Record successive residues, newest first. At step t the previous
2d+1 entries already contain every low bit needed at the next order. -/
namespace GraphCounts.BitLayer
open Finset

def span (d : ℕ) := 2*d+1
def steps (d : ℕ) := height d * span d
def level (d t : ℕ) := t / span d

noncomputable def residue (d t : ℕ) :=
  binEval (coeff d) (2*d) (base d+t) % 2^(level d t+1)

noncomputable def past (d t i : ℕ) :=
  if i < t then residue d (t-1-i) else 0

theorem span_pos (d : ℕ) : 0 < span d := Nat.succ_pos _

theorem order_at (d t : ℕ) : order d (level d t) (t % span d) = base d + t := by
  unfold order origin level
  rw [Nat.add_assoc,show 2*d+1 = span d from rfl,Nat.mul_comm (t/span d),Nat.div_add_mod]

theorem level_lt {d t : ℕ} (ht : t < steps d) : level d t < height d :=
  (Nat.div_lt_iff_lt_mul (span_pos _)).mpr ht

theorem used {d t : ℕ} (hd : 1 ≤ d) (ht : t < steps d) :
    required d (base d+t) :=
  ⟨d,level d t,t%span d,hd,le_rfl,level_lt ht,
    Nat.le_of_lt_succ (Nat.mod_lt t (span_pos d)),(order_at d t).symm⟩

theorem past_level {d t i : ℕ} (b : span d ≤ t) (hi : i ≤ 2*d) :
    level d t ≤ level d (t-1-i)+1 := by
  have e : t ≤ t-1-i + span d := by unfold span at *; omega
  have v : t / span d ≤ (t-1-i + span d)/span d := Nat.div_le_div_right e
  rw [Nat.add_div_right _ (span_pos d)] at v
  exact v

theorem forecast (d t : ℕ) :
    predict (2^level d t) (2*d) (past d t) =
      binEval (coeff d) (2*d) (base d+t) % 2^level d t := by
  by_cases b : span d ≤ t
  · let x := base d+t-span d
    have e : x+2*d+1 = base d+t := by unfold x span at *; omega
    rw [← e]
    apply predict_ok (Nat.two_pow_pos _)
    intro i hi
    rw [past,if_pos (by unfold span at b; omega),residue,
      show base d+(t-1-i) = x+2*d-i by unfold span at b; omega]
    exact (Nat.mod_modEq _ _).of_dvd (Nat.pow_dvd_pow _ (past_level b hi))
  · rw [level,Nat.div_eq_of_lt (by omega),pow_zero]
    simp [predict,minus,Nat.mod_one]

theorem update_value {d t : ℕ} (hd : 1 ≤ d) (ht : t < steps d) :
    predict (2^level d t) (2*d) (past d t) + 2^level d t * probe (base d+t) =
      residue d t := by
  have b := probe_eq (j := t % span d) hd (level_lt ht) (Nat.le_of_lt_succ (Nat.mod_lt t (span_pos d)))
  change probe (order d _ _) = bit (binEval _ _ (order d _ _)) _ at b
  rw [order_at] at b
  rw [forecast,b,join_bit]
  rfl

end GraphCounts.BitLayer
