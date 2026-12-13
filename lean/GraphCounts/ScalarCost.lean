import GraphCounts.WeightCost

/-! Composition rules for arithmetic computations indexed by a family of inputs.
The radius bounds small arguments numerically and large inputs by bit length. -/
namespace GraphCounts.Arithmetic
open Mark.Joint

structure Scalar where
  val : ℕ
  log : List Event

namespace Scalar

def lit (x : ℕ) : Scalar := ⟨x,[]⟩
def bin (op : Op) (x y : Scalar) : Scalar :=
  let e : Event := ⟨op,x.val,y.val⟩
  ⟨e.out,e::(x.log ++ y.log)⟩
def fact (x : Scalar) : Scalar := ⟨x.val.factorial,(factorialTrace x.val).2 ++ x.log⟩
def power (x y : Scalar) : Scalar :=
  ⟨x.val^y.val,(powerTrace x.val y.val).2 ++ x.log ++ y.log⟩
def pairs (x : Scalar) : Scalar := ⟨x.val.choose 2,(chooseTrace x.val 2).2 ++ x.log⟩

theorem cost_append (a b : List Event) : cost (a++b) = cost a + cost b := by
  simp [cost]

variable {ι : Type} {R : ι → ℕ} {x y : ι → Scalar}

def Controlled (R : ι → ℕ) (x : ι → Scalar) : Prop :=
  ∃ p, NatPolynomial p ∧ ∀ i, (x i).val ≤ 2^(p (R i)) ∧ cost (x i).log ≤ p (R i)

def Small (R : ι → ℕ) (x : ι → Scalar) : Prop :=
  ∃ p, NatPolynomial p ∧ ∀ i, (x i).val ≤ p (R i)

theorem input {v : ι → ℕ} {p} (hp : NatPolynomial p) (h : ∀ i, v i ≤ 2^p (R i)) :
    Controlled R (fun i => lit (v i)) :=
  ⟨p,hp,fun i => ⟨h i,Nat.zero_le _⟩⟩

theorem scalar {v : ι → ℕ} (h : ∀ i, v i ≤ R i) :
    Controlled R (fun i => lit (v i)) :=
  input .var fun i => (h i).trans Nat.lt_two_pow_self.le

theorem constant (c : ℕ) : Controlled R (fun _ => lit c) :=
  input (.const c) fun _ => Nat.lt_two_pow_self.le

theorem bin_le {a b r : ℕ} (op : Op) (ha : a ≤ 2^r) (hb : b ≤ 2^r) :
    op.eval a b ≤ 2^(r+r+1) := by
  have h := ha.trans (Nat.pow_le_pow_right (by decide) (show r ≤ r+r+1 by omega))
  cases op with
  | add =>
    rw [pow_succ]
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show r ≤ r+r by omega)
    simp only [Op.eval]
    omega
  | sub => exact (Nat.sub_le _ _).trans h
  | mul => exact (Mark.mul_bits ha hb).trans (Nat.pow_le_pow_right (by decide) (by omega))
  | div => exact (Nat.div_le_self _ _).trans h
  | mod => exact (Nat.mod_le _ _).trans h

theorem Controlled.bin (hx : Controlled R x) (hy : Controlled R y) (op : Op) :
    Controlled R (fun i => Scalar.bin op (x i) (y i)) := by
  obtain ⟨p,hp,a⟩ := hx
  obtain ⟨q,hq,b⟩ := hy
  have h := hp.add hq
  refine ⟨_,((h.add h).add (.const 1)).add (charge_poly.comp h),fun i => ?_⟩
  let r := p (R i) + q (R i)
  have u : (x i).val ≤ 2^r := (a i).1.trans (Nat.pow_le_pow_right (by decide)
    (Nat.le_add_right _ _))
  have v : (y i).val ≤ 2^r := (b i).1.trans (Nat.pow_le_pow_right (by decide)
    (Nat.le_add_left _ _))
  have k := Nat.add_le_add (a i).2 (b i).2
  have e : cost [⟨op,(x i).val,(y i).val⟩] ≤ charge r := by
    have t : Fits r [⟨op,(x i).val,(y i).val⟩] := by
      intro e he
      obtain rfl := List.mem_singleton.mp he
      exact ⟨u,v⟩
    simpa using cost_le t
  refine ⟨(bin_le op u v).trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)),?_⟩
  change cost ([_] ++ ((x i).log ++ (y i).log)) ≤ r+r+1+charge r
  rw [cost_append,cost_append]
  unfold r at *
  omega

theorem Controlled.fact (hx : Controlled R x) (s : Small R x) :
    Controlled R (fun i => Scalar.fact (x i)) := by
  obtain ⟨p,hp,a⟩ := hx
  obtain ⟨q,hq,b⟩ := s
  have sq := hq.mul hq
  refine ⟨_,sq.add ((hq.mul (charge_poly.comp sq)).add hp),fun i => ⟨?_,?_⟩⟩
  · exact (Mark.fact_bits (b i)).trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  · simp only [Scalar.fact,cost_append]
    have h := cost_le (factorial_fits (b i))
    rw [factorialTrace,product_length] at h
    exact (Nat.add_le_add (h.trans (Nat.mul_le_mul_right _ (b i))) (a i).2).trans
      (Nat.le_add_left _ _)

theorem Controlled.pairs (hx : Controlled R x) (s : Small R x) :
    Controlled R (fun i => Scalar.pairs (x i)) := by
  obtain ⟨p,hp,a⟩ := hx
  obtain ⟨q,hq,b⟩ := s
  refine ⟨_,(hq.mul hq).add ((choose_budget_poly.comp hq).add hp),fun i => ⟨?_,?_⟩⟩
  · exact ((Mark.choose_bits (b i)).trans Nat.lt_two_pow_self.le).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  · simp only [Scalar.pairs,cost_append]
    exact (Nat.add_le_add (choose_cost (b i) 2) (a i).2).trans (Nat.le_add_left _ _)

theorem Controlled.power (hx : Controlled R x) (hy : Controlled R y) (s : Small R y) :
    Controlled R (fun i => Scalar.power (x i) (y i)) := by
  obtain ⟨p,hp,a⟩ := hx
  obtain ⟨q,hq,b⟩ := hy
  obtain ⟨t,ht,e⟩ := s
  have w := hp.mul ht
  refine ⟨_,w.add (((ht.mul (charge_poly.comp w)).add hp).add hq),fun i => ⟨?_,?_⟩⟩
  · simp only [Scalar.power]
    refine (Nat.pow_le_pow_left (a i).1 _).trans ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide)
      ((Nat.mul_le_mul_left _ (e i)).trans (Nat.le_add_right _ _))
  · simp only [Scalar.power,cost_append]
    have fit := product_fits (x := fun _ => (x i).val) (n := (y i).val) (fun _ _ => (a i).1)
    have h := cost_le (fit.mono (Nat.mul_le_mul_left _ (e i)))
    rw [product_length] at h
    exact (Nat.add_le_add (Nat.add_le_add (h.trans (Nat.mul_le_mul_right _ (e i)))
      (a i).2) (b i).2).trans (Nat.le_add_left _ _)

end Scalar
end GraphCounts.Arithmetic
