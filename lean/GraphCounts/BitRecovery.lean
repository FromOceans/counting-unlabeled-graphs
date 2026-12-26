import GraphCounts.SlidingMachine
import GraphCounts.FamilyPredicate

/-! A polynomial-time computation of a graph count from a context
providing the fixed bits at all required orders. -/
namespace GraphCounts.BitLayer
open While While.Params Mark.Joint Binary Finset
variable {X : Type} {C : Params X} {d n : X → ℕ} {o : X → ℕ → ℕ}

theorem patch {g : X → ℕ} (a : C.Small d) (b : C.Large g)
    (f : ℕ → X → ℕ) (v : ∀ i, C.Large (f i)) (k : ℕ) :
    C.Large (fun x => if d x < k then f (d x) x else g x) := by
  induction k with
  | zero => simpa using b
  | succ k ih =>
    convert (a.eq (Small.const C k)).choose (v k) ih using 1
    funext x
    by_cases e : d x = k
    · simp [e]
    · simp only [if_neg e,show d x < k+1 ↔ d x < k by omega]

theorem from_bits_coeff (a : C.Small d) (p : ∀ x, 1 ≤ d x) (g : C.Reads o)
    (ok : ∀ x N, required (d x) N → o x N = probe N)
    (i : ∀ x, Fin (2*d x+1)) (b : C.Small (fun x => (i x).val)) :
    C.Large (fun x => coeff (d x) (i x).val) := by
  have r := read_history (history_easy a p g ok)
  have D := (Small.const C 2).mul a
  have u := r (projection D.succ) ((D.weaken D.succ).sub (index_small D.succ))
  have v : C.Small (fun x => finalOrigin (d x)) :=
    (a.poly base_poly).add ((a.poly ((NatPolynomial.const 4).mul NatPolynomial.var.square)).mul
      (a.poly span_poly))
  have e := interpolate_large v D (fun x j => past (d x) (steps (d x)) (2*d x-j)) u i b
  let f := fun k x => if (i x).val < 128 then coeff k (i x).val else 0
  have w (k : ℕ) : C.Large (f k) :=
    patch b (Large.const C 0) (fun j _ => coeff k j) (fun j => Large.const C _) 128
  convert patch a e f w 64 using 1
  funext x
  have hi : (i x).val ≤ 2*d x := Nat.le_of_lt_succ (i x).isLt
  split
  · exact (if_pos (by omega : (i x).val < 128)).symm
  · exact (last_coeff (by omega) hi).symm

theorem from_bits_weight (v : C.Small n) (a : C.Small d) (p : ∀ x, 1 ≤ d x)
    (g : C.Reads o) (ok : ∀ x N, required (d x) N → o x N = probe N) :
    C.Large (fun x => weight (n x) (d x)) := by
  have s := ((Small.const C 2).mul a).succ
  have c := from_bits_coeff (a.weaken s) (fun z => p z.1)
    (g.pull (projection s)) (fun z => ok z.1) (fun z => z.2) (index_small s)
  have r : C.Large (fun x => normalized (n x) (d x)) := by
    simp only [expansion,binEval]
    refine While.Params.sum s (fun x i => (n x).choose i * coeff (d x) i) ?_
    simpa only [fastChoose_eq] using ((v.weaken s).choose (index_small s)).mul c
  have e := (r.mul (Large.shift v.pairs)).div (Large.shift (v.mul a))
  simpa only [scale_normalized,Nat.mul_div_cancel _ (Nat.two_pow_pos _)] using e

theorem from_bits (v : C.Small n) (g : C.Reads o)
    (ok : ∀ x N, required (n x) N → o x N = probe N) :
    C.Large (fun x => a (n x)) := by
  have p := (index_small v).succ
  have h := from_bits_weight (v.weaken v) p (fun _ => Nat.succ_pos _)
    (g.pull (projection v)) (by
      intro z N u
      obtain ⟨d,r,j,hd,e,b,c,t⟩ := u
      exact ok z.1 N ⟨d,r,j,hd,e.trans z.2.isLt,b,c,t⟩)
  have s := While.Params.sum v (fun x j => weight (n x) (j+1)) h
  have z : C.Large (fun x => weight (n x) 0) := by
    have w := scale_normalized
    have e (k : ℕ) : weight k 0 = a 0 * 2^(k.choose 2) := by
      simpa [normalized_zero] using (w k 0).symm
    simp only [e]
    exact (Large.const C _).mul (Large.shift v.pairs)
  have r : C.Large (fun x => (n x).factorial * a (n x)) := by
    simp only [grouped,sum_range_succ']
    exact s.add z
  simpa only [Nat.mul_div_cancel_left _ (Nat.factorial_pos _)] using r.div v.fact

end GraphCounts.BitLayer
