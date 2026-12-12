import GraphCounts.JointWork
import GraphCounts.UnaryReduction

/-! Count the entire histogram search space, even the cells discarded by
the tests. Charge one measured joint computation to every candidate. -/
namespace GraphCounts.Mark.Joint
open Finset Decode
variable {L : List ℕ} {n k r : ℕ}

def cellBound (k r : ℕ) := (r*r+1)*((r+1)*(r*r+1))^k

theorem cell_poly (k : ℕ) : NatPolynomial (cellBound k) := by
  have x := NatPolynomial.var
  have y := (x.mul x).add (.const 1)
  exact y.mul (((x.add (.const 1)).mul y).pow k)

theorem index_card (hn : n ≤ r) (hl : L.length ≤ k) (hd : ∀ d ∈ L, d ≤ r) :
    Fintype.card (Index L n) ≤ cellBound k r := by
  unfold Index cellBound
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_pi]
  apply Nat.mul_le_mul (Nat.add_le_add_right (choose_bits hn) _)
  have e (i : ↥L.toFinset) (_ : i ∈ univ) :
      Fintype.card (Fin (n+1) × Fin (i.val*n+1)) ≤ (r+1)*(r*r+1) := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    exact Nat.mul_le_mul (Nat.add_le_add_right hn _)
      (Nat.add_le_add_right (Nat.mul_le_mul (hd _ (List.mem_toFinset.mp i.property)) hn) _)
  apply (prod_le_prod (fun _ _ => Nat.zero_le _) e).trans
  rw [prod_const,card_univ,Fintype.card_coe]
  exact Nat.pow_le_pow_right (by positivity) (L.toFinset_card_le.trans hl)

def workCap : ℕ → ℕ → ℕ
  | 0,r => work 0 r
  | k+1,r => workCap k r + work (k+1) r

theorem cap_poly (k : ℕ) : NatPolynomial (workCap k) := by
  induction k with
  | zero => exact work_poly 0
  | succ k ih => exact ih.add (work_poly _)

theorem cap_le {l : ℕ} (h : l ≤ k) (r : ℕ) : work l r ≤ workCap k r := by
  induction k with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero h; exact le_rfl
  | succ k ih =>
    rw [workCap]
    rcases h.eq_or_lt with e | lt
    · subst l; exact Nat.le_add_left _ _
    · exact (ih (Nat.le_of_lt_succ lt)).trans (Nat.le_add_right _ _)

def stretchFactor (n : ℕ) := 2*(n*n)+1
def poolBound (k r : ℕ) :=
  (r+1)*(cellBound k r * workCap k (stretchFactor r * r))

theorem pool_poly (k : ℕ) : NatPolynomial (poolBound k) := by
  have v := NatPolynomial.var
  have t := ((NatPolynomial.const 2).mul (v.mul v)).add (.const 1)
  exact (v.add (.const 1)).mul ((cell_poly k).mul ((cap_poly k).comp (t.mul v)))

def charge (oracle : ℕ → ℕ) (L : List ℕ) (n : ℕ) (j : Fin (n+1)) (i : Index L n) :=
  let t := stretchFactor n
  (measured oracle (dilate t L) (t*n) j.val (multAt t (multiplicities i))
    (sumAt t (sums i))).2

def pool (oracle : ℕ → ℕ) (L : List ℕ) (n : ℕ) :=
  ∑ j : Fin (n+1), ∑ i : Index L n, charge oracle L n j i

theorem pool_le (oracle : ℕ → ℕ) (hn : n ≤ r) (hl : L.length ≤ k) (hd : ∀ d ∈ L, d ≤ r) :
    pool oracle L n ≤ poolBound k r := by
  have ht : stretchFactor n ≤ stretchFactor r :=
    Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul hn hn)) _
  have h (j : Fin (n+1)) (i : Index L n) (_ : i ∈ univ) :
      charge oracle L n j i ≤ workCap k (stretchFactor r*r) := by
    have hc := (Nat.le_of_lt_succ j.isLt).trans
      (hn.trans (Nat.le_mul_of_pos_left r (show 0 < stretchFactor r by unfold stretchFactor; omega)))
    have ha : ∀ d ∈ dilate (stretchFactor n) L, d ≤ stretchFactor r*r := by
      intro d h
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
      exact Nat.mul_le_mul ht (hd x hx)
    exact (work_le _ _ _ (Nat.mul_le_mul ht hn) hc ha).trans
      (cap_le (by rw [dilate,List.length_map]; exact hl) _)
  have row (j : Fin (n+1)) (_ : j ∈ univ) :
      (∑ i : Index L n, charge oracle L n j i) ≤ cellBound k r * workCap k (stretchFactor r*r) := by
    apply (sum_le_sum (h j)).trans
    rw [sum_const,card_univ,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (index_card hn hl hd)
  apply (sum_le_sum row).trans
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_right hn 1)

end GraphCounts.Mark.Joint

namespace GraphCounts.Decode
open Mark.Joint
variable {k : ℕ}

def poolSize (k r : ℕ) := scaleBound k r*r + scaleBound k r
def tupleWork (k r : ℕ) := poolBound (2*k+2) (poolSize k r)

theorem tupleWork_poly (k : ℕ) : NatPolynomial (tupleWork k) := by
  have v := NatPolynomial.var
  have b := (((((NatPolynomial.const 2).mul v.square).add (.const 1)).mul
    (.const (2^k))).add v).add (.const 2)
  have s : NatPolynomial (scaleBound k) :=
    ((NatPolynomial.const (2+2^k)).mul (b.pow (2^k))).add (.const 2)
  exact (pool_poly _).comp ((s.mul v).add s)

theorem tupleWork_le (oracle : ℕ → ℕ) (n : Fin k → ℕ) :
    pool oracle (planMarks k (tagsFor n)) (planSize n) ≤ tupleWork k (totalSize n) :=
  pool_le oracle ((planSize_le n).trans (Nat.le_add_right _ _)) (planMarks_length _ _)
    (fun d hd => (planMarks_le n d hd).trans (Nat.le_add_left _ _))

end GraphCounts.Decode


namespace GraphCounts.UnaryVerifier
open Mark.Joint Decode Decode.Row Decode.Row.Tables
open Tableau.Tape.GridClause.Layout.Joint.Source.Certificate
variable {A Q : Type} [Fintype A] [Fintype Q] (V : UnaryVerifier A Q)

noncomputable def groups := Fintype.card (Sigma (colors V.start V.accept V.rule)) + (6+6)

noncomputable def chargeBound (n : ℕ) :=
  V.candidates n * tupleWork V.groups (V.groups * groupBudget (V.steps n + 1) 6)

theorem charge_poly : NatPolynomial V.chargeBound :=
  V.candidates_poly.mul ((tupleWork_poly V.groups).comp
    ((NatPolynomial.const V.groups).mul ((Tables.budget_poly 6).comp (V.steps_poly.add (.const 1)))))

abbrev Targets (n : ℕ) := Decode.Row.Accepted
  (pass V.codec n (V.length n) V.start V.accept V.rule (V.steps n))
    (groupBudget (V.steps n+1) 6)

noncomputable def jointCharge (n : ℕ) (oracle : ℕ → ℕ) :=
  ∑ b : V.Targets n,
    pool oracle (planMarks V.groups (tagsFor (sizes b.val))) (planSize (sizes b.val))

theorem jointCharge_le (n : ℕ) (oracle : ℕ → ℕ) :
    V.jointCharge n oracle ≤ V.chargeBound n := by
  have each (b : V.Targets n) (_ : b ∈ Finset.univ) :
      pool oracle (planMarks V.groups (tagsFor (sizes b.val))) (planSize (sizes b.val)) ≤
      tupleWork V.groups (V.groups * groupBudget (V.steps n+1) 6) :=
    (tupleWork_le oracle (sizes b.val)).trans
      (poly_mono (tupleWork_poly _) (Layout.box_size b.val))
  apply (Finset.sum_le_sum each).trans
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (terms_le V.codec n (V.length n) V.start V.accept V.rule V.steps)

end GraphCounts.UnaryVerifier