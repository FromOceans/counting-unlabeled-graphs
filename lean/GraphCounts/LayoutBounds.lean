import GraphCounts.RawEvaluation

/-! Bounds for the numerical row checks on arbitrary symmetric targets.
The coordinate count K is fixed throughout the construction. -/
namespace GraphCounts.Decode.Row.Tables
open Finset Mark.Joint
variable {m K k : ℕ}

theorem endpoint_poly (K : ℕ) : NatPolynomial (fun m => endpoint m K) :=
  (NatPolynomial.const 2).mul ((((common_poly K).add (.const 1)).mul
    (.const 256)).pow (4*2^K))

def rowCap (K m : ℕ) :=
  m + groupBudget m K + endpoint m K + (commonRadius m K + 1)*256 + 1

theorem rowCap_poly (K : ℕ) : NatPolynomial (rowCap K) :=
  (((NatPolynomial.var.add (budget_poly K)).add (endpoint_poly K)).add
    (((common_poly K).add (.const 1)).mul (.const 256))).add (.const 1)

theorem band_limits (j : ℕ) (hj : j < K) :
    let z := searchBand (commonRadius m K) m j
    z.1 ≤ rowCap K m ∧ z.2 ≤ rowCap K m := by
  intro z
  have h := search_spec (common_ge m K) j
  have a : z.2 ≤ endpoint m K := h.2.2.1.trans (scale_bound _ hj.le)
  have b : z.1 ≤ z.2 := h.2.1
  unfold rowCap
  omega

theorem floors (S : Finset ℕ) (hs : S ⊆ range K) :
    floorProduct (fun j => (searchBand (commonRadius m K) m j).1) S ≤ rowCap K m ^ K := by
  unfold floorProduct
  have e (j) (hj : j ∈ S) := (band_limits (m := m) j (mem_range.mp (hs hj))).1
  apply (prod_le_prod (fun _ _ => Nat.zero_le _) e).trans
  rw [prod_const]
  exact Nat.pow_le_pow_right (by unfold rowCap; omega)
    ((card_le_card hs).trans (card_range K).le)

def rowLimit (K m : ℕ) :=
  let R := rowCap K m
  (R+1)*R^K + radius R R K + 2*(K+1)*(R*R+1) + (R+1)*R + R

theorem rowLimit_poly (K : ℕ) : NatPolynomial (rowLimit K) := by
  have x := rowCap_poly K
  have y := x.add (.const 1)
  have z := x.add (y.mul (.const (2^K+2*K+4)))
  exact ((((y.mul (x.pow K)).add z).add
    ((NatPolynomial.const (2*(K+1))).mul ((x.mul x).add (.const 1)))).add (y.mul x)).add x

theorem row_limits (b : Box k (groupBudget m K)) (S : Finset ℕ) (hs : S ⊆ range K)
    (i j l : Fin k) :
    let u := target b
    let M := rowLimit K m
    (u.cycles i+1) * floorProduct (fun a => (searchBand (commonRadius m K) m a).1) S ≤ M ∧
    radius m (u.cycles i) S.card ≤ M ∧
    2*(S.card+1)*(u.cycles i*u.cycles j+1) ≤ M ∧
    matrixScore u m i j l ≤ M ∧
    sizes b i + u.cycles i * (u.cycles i-1) ≤ M ∧
    denominator (commonRadius m K) ≤ M := by
  intro u M
  let R := rowCap K m
  have e : groupBudget m K ≤ R := by unfold R rowCap; omega
  have hm : m ≤ R := by unfold R rowCap; omega
  have hc (a) : u.cycles a ≤ R := (Nat.le_of_lt_succ (b.val.2.1 a).isLt).trans e
  have hd := (card_le_card hs).trans (card_range K).le
  have a := Nat.mul_le_mul (Nat.add_le_add_right (hc i) 1) (floors (m := m) S hs)
  have r : radius m (u.cycles i) S.card ≤ radius R R K := by
    unfold radius
    gcongr
    exact hc i
    decide
  have t := Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.add_le_add_right hd 1))
    (Nat.add_le_add_right (Nat.mul_le_mul (hc i) (hc j)) 1)
  have v : matrixScore u m i j l ≤ R*R :=
    ((Nat.sub_le _ _).trans (Nat.sub_le _ _)).trans
      ((Nat.le_of_lt_succ (b.val.2.2.2 l i).isLt).trans (Nat.mul_le_mul e e))
  have f : sizes b i ≤ R := (Nat.le_of_lt_succ (b.val.1 i).isLt).trans e
  have g := Nat.mul_le_mul (hc i) ((Nat.sub_le (u.cycles i) 1).trans (hc i))
  have p : denominator (commonRadius m K) ≤ R :=
    (denominator_bounds _).2.trans (by unfold R rowCap; omega)
  have h : R*R ≤ (R+1)*R := Nat.mul_le_mul_right _ (Nat.le_succ _)
  change _ ≤ (R+1)*R^K at a
  have eq : M = (R+1)*R^K + radius R R K + 2*(K+1)*(R*R+1) + (R+1)*R + R := rfl
  omega

end GraphCounts.Decode.Row.Tables
