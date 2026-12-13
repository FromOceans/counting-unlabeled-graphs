import GraphCounts.TargetCheck

/-! Include the initial feasibility tests over all marks. No histogram
validity assumptions are made in the cost bound. -/
namespace GraphCounts.Arithmetic
open Scalar Decode Mark.Joint
variable {k : ℕ}

def feasible (d c m f : ℕ) :=
  (Check.lt (lit 0) (lit d)).both ((Check.le (lit m) (lit c)).both
    (Check.le (lit f) (bin .mul (lit d) (lit c))))

theorem feasible_ok (d c m f : ℕ) :
    (feasible d c m f).ok = true ↔ 0 < d ∧ m ≤ c ∧ f ≤ d*c := by
  simp [feasible,Check.both,Check.lt,Check.le,Check.test,lit,bin,Event.out,Op.eval]

structure FeasibleInput where
  r : ℕ
  d : ℕ
  c : ℕ
  m : ℕ
  f : ℕ
  hd : d ≤ r
  hc : c ≤ r
  hm : m ≤ r
  hf : f ≤ r

theorem feasible_control : Check.Bounded FeasibleInput.r (fun i => feasible i.d i.c i.m i.f) := by
  have d := scalar FeasibleInput.hd
  have c := scalar FeasibleInput.hc
  exact (Check.test_bound (fun x y => decide (x < y)) (constant 0) d).both
    ((Check.test_bound (fun x y => decide (x ≤ y)) (scalar FeasibleInput.hm) c).both
      (Check.test_bound (fun x y => decide (x ≤ y)) (scalar FeasibleInput.hf) (d.bin c .mul)))

def cellCheck (n : Fin k → ℕ) (u : Target k) (j : Cycles n) (i : HistogramIndex n) :=
  let m := multiplicities i
  let f := sums i
  let a := Check.eq (lit (f 1)) (lit j.val)
  let b := Check.all (fun d => feasible d j.val (m d) (f d)) (marks n)
  (a.both b).both (targetCheck u (tagsFor n) j.val i.1.val m f)

theorem cell_ok (n : Fin k → ℕ) (u : Target k) (j : Cycles n) (i : HistogramIndex n) :
    (cellCheck n u j i).ok = Enumeration.keep n u j i := by
  apply Bool.eq_iff_iff.mpr
  simp only [cellCheck,Check.both,Bool.and_eq_true,Check.all_ok,feasible_ok,target_ok,
    Check.eq,Check.test,lit,decide_eq_true_eq,Enumeration.keep]

theorem mult_le {L : List ℕ} {N : ℕ} (i : Index L N) (d : ℕ) : multiplicities i d ≤ N := by
  unfold multiplicities
  split
  · exact Nat.le_of_lt_succ (Fin.isLt _)
  · exact Nat.zero_le _

theorem compare_fee {x y r : ℕ} (hx : x ≤ r) (hy : y ≤ r) :
    (Check.eq (lit x) (lit y)).fee ≤ charge r := by
  have a := bits (hx.trans Nat.lt_two_pow_self.le)
  have b := bits (hy.trans Nat.lt_two_pow_self.le)
  simp only [Check.eq,Check.test,lit,cost,List.map_nil,List.sum_nil,zero_add]
  exact Nat.pow_le_pow_left (Nat.add_le_add (Nat.add_le_add_left a 1) b) 2

def filterSize (r : ℕ) := r*r+2*r

theorem filterSize_poly : NatPolynomial filterSize :=
  (NatPolynomial.var.mul .var).add ((NatPolynomial.const 2).mul .var)

theorem cell_check_budget (k : ℕ) :
    ∃ P, NatPolynomial P ∧ ∀ (n : Fin k → ℕ) (u : Target k) (r : ℕ),
      poolSize k (totalSize n) ≤ r →
      (∀ a, u.cycles a ≤ r) → (∀ a, u.fixed a ≤ r) → (∀ a b, u.matrix a b ≤ r*r) →
      ∀ (j : Cycles n) (i : HistogramIndex n), (cellCheck n u j i).fee ≤ P r := by
  obtain ⟨A,hA,g⟩ := feasible_control
  obtain ⟨B,hB,t⟩ := target_control k
  have l := (NatPolynomial.const 1).add ((NatPolynomial.const (2*k+2)).mul
    ((hA.comp filterSize_poly).add (.const 1)))
  refine ⟨_,(((charge_poly.add l).add (.const 1)).add
    (hB.comp filterSize_poly)).add (.const 1),?_⟩
  intro n u r hr hcy hfi hma j i
  have hn := (planSize_le n).trans ((Nat.le_add_right _ _).trans hr)
  have hs : scaleBound k (totalSize n) ≤ r := (Nat.le_add_left _ _).trans hr
  have hc := (Nat.le_of_lt_succ j.isLt).trans hn
  have a : r ≤ filterSize r := by unfold filterSize; omega
  have b : r*r ≤ filterSize r := Nat.le_add_right _ _
  have hp (x : Fin k) := (tag_le_scale n x.val (Finset.mem_range.mpr x.isLt)).trans hs
  have hm (d) := (mult_le i d).trans (hn.trans a)
  have hf (d) (hd : d ≤ r) := (cellSums_le i d).trans ((Nat.mul_le_mul hd hn).trans b)
  have e := (Nat.le_of_lt_succ i.1.isLt).trans ((Mark.choose_bits hn).trans b)
  have two := (cellSums_le i 2).trans ((Nat.mul_le_mul_left 2 hn).trans
    (show 2*r ≤ filterSize r from Nat.le_add_left _ _))
  have target := t ⟨filterSize r,u,tagsFor n,j.val,i.1.val,multiplicities i,sums i,
    hc.trans a,e,fun x => (hp x).trans a,fun x => hf _ (hp x),fun _ => hm _,two,
    fun x => (cellWeight_le n x).trans (hs.trans a),fun x => (hcy x).trans a,
    fun x => (hfi x).trans a,fun x y => (hma x y).trans b⟩
  have first := compare_fee ((cellSums_le i 1).trans (by simpa using hn :
    1 * planSize n ≤ r)) hc
  have each (d) (hd : d ∈ marks n) :
      (feasible d j.val (multiplicities i d) (sums i d)).fee ≤ A (filterSize r) := by
    have q := (planMarks_le n d hd).trans hs
    exact g ⟨_,_,_,_,_,q.trans a,hc.trans a,hm d,hf d q⟩
  have scan := Check.all_fee (f := fun d => feasible d j.val (multiplicities i d) (sums i d))
    (marks n) each
  have z := scan.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (planMarks_length k (tagsFor n))) 1)
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add first z) 1) target) 1

end GraphCounts.Arithmetic
