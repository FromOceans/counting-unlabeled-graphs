import GraphCounts.RowProduct

/-! Multiplication over variable-length prime intervals. -/
namespace GraphCounts.Arithmetic
open Scalar Decode Mark.Joint Finset

theorem list_product {r : ℕ} (l : List ℕ) (h : ∀ x ∈ l, x ≤ r) (hl : l.length ≤ r) :
    (fixedProd lit l).val ≤ 2^(r*l.length) ∧
    cost (fixedProd lit l).log ≤ l.length * charge (r*r) := by
  induction l with
  | nil => simp [fixedProd,lit,cost]
  | cons x l ih =>
    obtain ⟨hx,t⟩ := List.forall_mem_cons.mp h
    rw [List.length_cons] at hl
    obtain ⟨a,b⟩ := ih t (by omega)
    have u : x ≤ 2^r := hx.trans Nat.lt_two_pow_self.le
    have v : (fixedProd lit l).val ≤ 2^(r*r) := a.trans
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega)))
    have z : x ≤ 2^(r*r) := u.trans (Nat.pow_le_pow_right (by decide) (by nlinarith))
    have e : (Event.mk .mul x (fixedProd lit l).val).cost ≤ charge (r*r) :=
      Nat.pow_le_pow_left (Nat.add_le_add (Nat.add_le_add_left (bits z) 1) (bits v)) _
    rw [fixedProd,List.length_cons]
    constructor
    · rw [Nat.mul_succ,add_comm]
      exact Mark.mul_bits u a
    · rw [Nat.succ_mul,add_comm]
      simp only [bin,lit,List.nil_append,cost,List.map_cons,List.sum_cons]
      exact Nat.add_le_add e b

structure Factor where
  data : Scalar
  extra : ℕ

def primeProduct (a b : ℕ) : Factor :=
  ⟨fixedProd lit (interval a b),intervalFee a b⟩

theorem primeProduct_val (a b : ℕ) :
    (primeProduct a b).data.val = ∏ x ∈ primeBand a b, x := by
  have nd : (interval a b).Nodup := List.nodup_range.filter _
  simp only [primeProduct,fixed_val,lit]
  rw [← List.prod_toFinset _ nd,interval_set]

variable {ι α : Type} {R : ι → ℕ}

structure Ready (R : ι → ℕ) (f : ι → Factor) : Prop where
  ctrl : Controlled R (fun i => (f i).data)
  scan : FeeBound R (fun i => (f i).extra)

theorem primeProduct_bound {a b : ι → ℕ} {P} (hp : NatPolynomial P)
    (ha : ∀ i, a i ≤ P (R i)) (hb : ∀ i, b i ≤ P (R i)) :
    Ready R (fun i => primeProduct (a i) (b i)) := by
  constructor
  · have p := hp.mul hp
    refine ⟨_,p.add (hp.mul (charge_poly.comp p)),fun i => ?_⟩
    have len := (interval_le (a i) (b i)).trans (hb i)
    have le (x) (h : x ∈ interval (a i) (b i)) : x ≤ P (R i) :=
      (List.mem_range.mp (List.mem_filter.mp h).1).le.trans (hb i)
    obtain ⟨u,v⟩ := list_product _ le len
    exact ⟨u.trans (Nat.pow_le_pow_right (by decide)
      ((Nat.mul_le_mul_left _ len).trans (Nat.le_add_right _ _))),
      (v.trans (Nat.mul_le_mul_right _ len)).trans (Nat.le_add_left _ _)⟩
  · obtain ⟨Q,hQ,g⟩ := interval_bound
    exact ⟨_,hQ.comp hp,fun i => g (ha i) (hb i)⟩

def productOf (f : α → Factor) (l : List α) : Factor :=
  ⟨fixedProd (fun j => (f j).data) l,(l.map fun j => (f j).extra).sum⟩

theorem product_ready {f : ι → α → Factor} (l : List α)
    (h : ∀ j ∈ l, Ready R (fun i => f i j)) :
    Ready R (fun i => productOf (f i) l) := by
  induction l with
  | nil => exact ⟨constant 1,_,.const 0,fun _ => le_rfl⟩
  | cons j l ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp h
    have y := ih b
    obtain ⟨P,hP,p⟩ := a.scan
    obtain ⟨Q,hQ,q⟩ := y.scan
    refine ⟨a.ctrl.bin y.ctrl .mul,_,hP.add hQ,fun i => ?_⟩
    simp only [productOf,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (p i) (q i)

end GraphCounts.Arithmetic
