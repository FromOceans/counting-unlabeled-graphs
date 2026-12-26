import GraphCounts.SkewPlane

/-! A change of precision profile costs no surplus observations.
At the two ends of a run use triangular queries only for digits
which have not already been determined. -/
namespace GraphCounts.BitLayer.Compact
open Finset Taper Factored Triangle

variable {d t w h i j u v : ℕ} {x y : ℕ → ℕ}

def Flat (d h : ℕ) (x y : ℕ → ℕ) := ∀ i < d, x i ≡ y i [MOD 2^h]

def lane (d i p : ℕ) := col d i + p*stride d

theorem bit_eq {a b : ℕ} (r : a ≡ b [MOD 2^u]) (e : h < u) :
    bit a h = bit b h := by
  rw [← low_bit a e,← low_bit b e,show a%2^u = b%2^u from r]

theorem bit_step {a b : ℕ} (r : a ≡ b [MOD 2^h]) (e : bit a h = bit b h) :
    a ≡ b [MOD 2^(h+1)] := by
  unfold Nat.ModEq
  rw [← join_bit,← join_bit,e,show a%2^h = b%2^h from r]

theorem plain {p : ℕ} (r : Flat d h x y)
    (g : ∀ i < d, Same d (lane d i p) h x y ∨ bit (x i) h = bit (y i) h) :
    Flat d (h+1) x y := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | h i ih =>
    apply bit_step (r i hi)
    rcases g i hi with o|e
    · have b : evaluate d (lane d i p) (known x i h) = evaluate d (lane d i p) (known y i h) := by
        apply sum_congr rfl
        intro j hj
        have a := mem_range.mp hj
        have z : known x i h j = known y i h j := by
          unfold known
          split
          · exact ih j (by assumption) a
          · exact r j a
        rw [z]
      have e := (pivot hi p h x).symm
      change bit (x i) h ≡ correct (bit (evaluate d (lane d i p) x) h)
        (bit (evaluate d (lane d i p) (known x i h)) h) [MOD 2] at e
      unfold Same at o
      rw [o,b] at e
      have z := e.trans (pivot hi p h y)
      unfold Nat.ModEq bit at z
      simpa only [Nat.mod_mod] using z
    · exact e

theorem diagonal {p : ℕ} {f g : ℕ → ℕ} (a : j < w) (b : w ≤ d)
    (r : ∀ i < j, f i ≡ g i [MOD 2])
    (e : binEval f (w-1) (j+p*stride d) ≡ binEval g (w-1) (j+p*stride d) [MOD 2]) :
    f j ≡ g j [MOD 2] := by
  have z (v : ℕ → ℕ) : binEval v (w-1) (j+p*stride d) ≡
      (∑ i ∈ range j, j.choose i * v i) + v j [MOD 2] := by
    rw [binEval,show w-1+1 = w by omega]
    apply Nat.ModEq.trans (b := ∑ i ∈ range w, j.choose i * v i)
    · apply sum_cong
      intro i hi
      exact (translate ((show i ≤ 2*d by omega).trans_lt (Nat.lt_size_self _)) _ p).mul_right _
    have q : (∑ i ∈ range (j+1), j.choose i * v i) = ∑ i ∈ range w, j.choose i * v i := by
      apply sum_subset (range_mono a)
      intro i _ ne
      rw [Nat.choose_eq_zero_of_lt (by simp only [mem_range] at ne; omega),zero_mul]
    rw [← q,sum_range_succ,Nat.choose_self,one_mul]
  exact (sum_cong (D := j) (fun i hi => (r i hi).mul_left (j.choose i))).add_left_cancel
    ((z f).symm.trans (e.trans (z g)))

theorem staggered {p : ℕ} (a : 0 < w) (b : t+w ≤ d) (c : 2*d ≤ p*stride d)
    (l : Low d t h x y) (u : Quiet d t w h x) (v : Quiet d t w h y)
    (g : ∀ j < w, let N := lane d (t+j) p
      Same d N (h+shift N (col d t)) x y ∨ digit d t h x j = digit d t h y j) :
    Low d t (h+1) x y := by
  apply next_low l u v
  intro j hj
  induction j using Nat.strong_induction_on with
  | h j ih =>
    rcases g j hj with o|e
    · apply diagonal (p := p) hj (by omega : w ≤ d) (fun i hi => ih i hi (by omega))
      have z := compare_row a b (by unfold lane; omega : 2*d ≤ lane d (t+j) p) l u v o
      rw [show lane d (t+j) p-col d t = j+p*stride d by unfold lane col; omega] at z
      exact z
    · rw [e]

end GraphCounts.BitLayer.Compact
