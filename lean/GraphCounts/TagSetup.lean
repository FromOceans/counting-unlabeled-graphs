import GraphCounts.PrimeCheck

/-! Generate the fixed number of tags for a target. Constants depending
only on the group count and coordinate index are part of the fixed plan. -/
namespace GraphCounts.Arithmetic
open Scalar Decode Mark.Joint
variable {k : ℕ}

structure Setup (k : ℕ) where
  n : Fin k → ℕ
  r : ℕ
  hn : ∀ i, n i ≤ r
  hs : scaleBound k (totalSize n) ≤ r

def totalRun (n : Fin k → ℕ) := fixedSum (fun i => lit (n i)) (indices k)

def baseRun (n : Fin k → ℕ) :=
  let t := totalRun n
  let x := bin .add (bin .mul (lit 2) (power t (lit 2))) (lit 1)
  bin .add (bin .add (bin .mul x (lit (2^k))) t) (lit 2)

theorem total_val (n : Fin k → ℕ) : (totalRun n).val = totalSize n := by
  rw [totalRun,fixedSum_val]; rfl

theorem base_val (n : Fin k → ℕ) : (baseRun n).val = planBase n := by
  simp only [baseRun,bin,Event.out,Op.eval,power,lit,total_val,planBase]

theorem base_control (k : ℕ) : Controlled Setup.r (fun i : Setup k => baseRun i.n) := by
  have t := fixedSum_bound (f := fun (i : Setup k) j => lit (i.n j))
    (fun j => scalar fun i : Setup k => i.hn j) (indices k)
  have x := ((constant 2).bin (t.power (constant 2) ⟨_,.const 2,fun _ => le_rfl⟩) .mul).bin
    (constant 1) .add
  exact ((x.bin (constant (2^k)) .mul).bin t .add).bin (constant 2) .add

def tagSetup (n : Fin k → ℕ) (i : Fin k) :=
  let x := power (baseRun n) (lit (2^i.val))
  let b := bin .add (bin .mul (lit 2) x) (lit 1)
  let t := tagRun x.val
  (t.1,cost b.log + t.2)

theorem tag_setup_val (n : Fin k → ℕ) (i : Fin k) :
    (tagSetup n i).1 = tagsFor n i := by
  simp only [tagSetup,tag_val,power,lit,base_val,tagsFor,primeTag]

theorem tag_limit (n : Fin k → ℕ) (i : Fin k) :
    2*(planBase n)^(2^i.val)+1 ≤ scaleBound k (totalSize n) := by
  have hb : 0 < planBase n := by unfold planBase; omega
  have a := Nat.mul_le_mul (show (2 : ℕ) ≤ 2+2^k from Nat.le_add_right _ _)
    (Nat.pow_le_pow_right hb (Nat.pow_le_pow_right (by decide : 0 < 2) i.isLt.le))
  change 2*planBase n ^ (2^i.val)+1 ≤ (2+2^k)*planBase n ^ (2^k)+2
  omega

def FeeBound {ι : Type} (r f : ι → ℕ) :=
  ∃ P, NatPolynomial P ∧ ∀ i, f i ≤ P (r i)

theorem fee_list {ι α : Type} {r : ι → ℕ} {f : ι → α → ℕ}
    (h : ∀ x, FeeBound r (fun i => f i x)) (l : List α) :
    FeeBound r (fun i => (l.map (f i)).sum) := by
  induction l with
  | nil => exact ⟨_,.const 0,fun _ => le_rfl⟩
  | cons x l ih =>
    obtain ⟨P,hP,a⟩ := h x
    obtain ⟨Q,hQ,b⟩ := ih
    exact ⟨_,hP.add hQ,fun i => by simp only [List.map_cons,List.sum_cons]; exact Nat.add_le_add (a i) (b i)⟩

theorem tag_setup_bound (j : Fin k) :
    FeeBound Setup.r (fun i : Setup k => (tagSetup i.n j).2) := by
  have x := (base_control k).power (constant (2^j.val)) ⟨_,.const _,fun _ => le_rfl⟩
  obtain ⟨P,hP,g⟩ := ((constant 2).bin x .mul).bin (constant 1) .add
  obtain ⟨Q,hQ,h⟩ := tag_bound
  refine ⟨_,hP.add hQ,fun i => Nat.add_le_add (g i).2 ?_⟩
  apply h
  simp only [power,base_val,lit]
  exact (tag_limit i.n j).trans i.hs

theorem tags_bound (k : ℕ) :
    FeeBound Setup.r (fun i : Setup k => ((indices k).map fun j => (tagSetup i.n j).2).sum) :=
  fee_list (f := fun (i : Setup k) j => (tagSetup i.n j).2) tag_setup_bound _

end GraphCounts.Arithmetic
