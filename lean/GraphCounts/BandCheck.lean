import GraphCounts.PrimeInterval

/-! Charge the numerical predicate at every pair of candidate endpoints
in each coordinate search. Scales and denominators are parameters here. -/
namespace GraphCounts.Arithmetic
open Decode Decode.Row Decode.Row.Tables Mark.Joint

def bandCheck (r m j : ℕ) (z : ℕ × ℕ) : Check :=
  let c := rangeTest (scale r j) (denominator r) m z.1 z.2 (interval z.1 z.2).length
  ⟨c.ok,c.fee + intervalFee z.1 z.2⟩

theorem band_ok (r m j : ℕ) (z : ℕ × ℕ) :
    (bandCheck r m j z).ok = passes r m j z := by
  apply Bool.eq_iff_iff.mpr
  simp only [bandCheck,rangeTest,Check.both,Check.eq,Check.le,Check.test,Scalar.bin,Scalar.lit,
    Event.out,Op.eval,interval_len,passes,Bool.and_eq_true,decide_eq_true_eq]

def findBand (r m j : ℕ) :=
  ((candidates r j).find? (fun z => (bandCheck r m j z).ok)).getD (0,0)

theorem findBand_eq (r m j : ℕ) : findBand r m j = searchBand r m j := by
  simp only [findBand,band_ok,searchBand]

def bandFee (K m j : ℕ) :=
  let r := commonRadius m K
  (Check.all (bandCheck r m j) (candidates r j)).fee

theorem band_budget (K : ℕ) :
    ∃ P, NatPolynomial P ∧ ∀ m (j : Fin K), bandFee K m j.val ≤ P m := by
  obtain ⟨P,hP,g⟩ := interval_bound
  obtain ⟨Q,hQ,q⟩ := range_control
  have a := ((endpoint_poly K).add (.const 1)).square
  have b := ((hQ.add hP).comp (rowCap_poly K)).add (.const 1)
  refine ⟨_,(NatPolynomial.const 1).add (a.mul b),?_⟩
  intro m j
  let r := commonRadius m K
  let M := rowCap K m
  have e : 2*scale r j.val ≤ endpoint m K := scale_bound r j.isLt.le
  have u : endpoint m K ≤ M := by unfold M rowCap; omega
  have d : denominator r ≤ M := (denominator_bounds r).2.trans (by unfold M rowCap r; omega)
  have hm : m ≤ M := by unfold M rowCap; omega
  have each (z : ℕ × ℕ) (hz : z ∈ candidates r j.val) :
      (bandCheck r m j.val z).fee ≤ Q M + P M := by
    obtain ⟨x,y⟩ := z
    simp only [candidates,List.mem_product,List.mem_range,Nat.lt_succ_iff] at hz
    have hx := hz.1.trans (e.trans u)
    have hy := hz.2.trans (e.trans u)
    exact Nat.add_le_add (q ⟨M,scale r j.val,denominator r,m,x,y,(interval x y).length,
      by omega,d,hm,hx,hy,(interval_le x y).trans hy⟩) (g hx hy)
  have h := Check.all_fee (f := bandCheck r m j.val) _ each
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (candidates_length r j.isLt.le)) 1)

def bandsFee (K m : ℕ) := ∑ j : Fin K, bandFee K m j.val

theorem bands_poly (K : ℕ) : FeeBound id (bandsFee K) := by
  obtain ⟨P,hP,g⟩ := band_budget K
  refine ⟨_,(NatPolynomial.const K).mul hP,fun m => ?_⟩
  apply (Finset.sum_le_sum (fun j _ => g m j)).trans
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  exact le_rfl

end GraphCounts.Arithmetic
