import Mathlib.Data.Nat.Size
import GraphCounts.PrimePlan
import GraphCounts.QueryBounds

/-! Uniform polynomial query bounds for the fully instantiated tuple decoder. -/
namespace GraphCounts.Mark.Joint

theorem NatPolynomial.pow {f} (hf : NatPolynomial f) (m : ℕ) :
    NatPolynomial (fun x => f x ^ m) := by
  induction m with
  | zero => simp only [pow_zero]; exact .const 1
  | succ m ih => simp only [pow_succ]; exact ih.mul hf

def envelope : ℕ → ℕ → ℕ
  | 0, x => bound 0 x
  | m+1, x => envelope m x + bound (m+1) x

theorem envelope_poly (m : ℕ) : NatPolynomial (envelope m) := by
  induction m with
  | zero => exact bound_poly 0
  | succ m ih => exact ih.add (bound_poly (m+1))

theorem le_envelope {l m : ℕ} (h : l ≤ m) (x : ℕ) : bound l x ≤ envelope m x := by
  induction m with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero h; exact le_rfl
  | succ m ih =>
    rw [envelope]
    rcases h.eq_or_lt with e | e
    · rw [e]; exact Nat.le_add_left _ _
    · exact (ih (Nat.le_of_lt_succ e)).trans (Nat.le_add_right _ _)

end GraphCounts.Mark.Joint

namespace GraphCounts.Decode
open Finset Mark.Joint

def scaleBound (k r : ℕ) :=
  let b := (2*r^2+1)*2^k + r + 2
  (2+2^k)*b^(2^k) + 2

def inputBound (k r : ℕ) :=
  let s := scaleBound k r
  let m := s*r+s
  (2*(m*m)+1)*m

def tupleBound (k r : ℕ) := envelope (2*k+2) (inputBound k r)

theorem tupleBound_poly (k : ℕ) : NatPolynomial (tupleBound k) := by
  have v := NatPolynomial.var
  have b := (((((NatPolynomial.const 2).mul v.square).add (.const 1)).mul
    (.const (2^k))).add v).add (.const 2)
  have s : NatPolynomial (scaleBound k) :=
    ((NatPolynomial.const (2+2^k)).mul (b.pow (2^k))).add (.const 2)
  have m := (s.mul v).add s
  exact (envelope_poly (2*k+2)).comp
    ((((NatPolynomial.const 2).mul (m.mul m)).add (.const 1)).mul m)

variable {k : ℕ} (n : Fin k → ℕ)

theorem groupScale_le (i : Fin k) : groupScale (tagsFor n) i ≤ scaleBound k (totalSize n) := by
  have hb : 2 ≤ planBase n := by unfold planBase; omega
  have w : TagWindow (tagsFor n) k (planBase n) (2*(totalSize n)^2) :=
    primeTag_window hb (by unfold planBase; omega)
  have hs : (range k).erase i.val ⊆ range k := erase_subset _ _
  apply (product_bounds w hs).2.trans
  apply le_trans _ (Nat.le_add_right _ 2)
  exact Nat.mul_le_mul (Nat.le_add_left _ _) (Nat.pow_le_pow_right (by omega : 0 < planBase n)
    (exponent_lt hs).le)

theorem planMarks_le (d : ℕ) (hd : d ∈ planMarks k (tagsFor n)) :
    d ≤ scaleBound k (totalSize n) := by
  simp only [planMarks,List.mem_dedup,List.mem_cons,List.mem_append,List.mem_map] at hd
  rcases hd with rfl | rfl | ⟨i,_,rfl⟩ | ⟨i,_,rfl⟩
  · simp only [scaleBound]; omega
  · simp only [scaleBound]; omega
  · have hb : 2 ≤ planBase n := by unfold planBase; omega
    apply (primeTag_spec hb i).2.2.trans
    apply le_trans _ (Nat.le_add_right _ 2)
    exact Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.pow_le_pow_right (by omega : 0 < planBase n)
      (Nat.pow_le_pow_right (by decide : 0 < 2) i.isLt.le))
  · exact groupScale_le n i

theorem planSize_le : planSize n ≤ scaleBound k (totalSize n) * totalSize n := by
  suffices h : ∀ l : List (Fin k), mergedSize (tagsFor n) n l ≤
      scaleBound k (totalSize n) * (l.map n).sum from h (indices k)
  intro l
  induction l with
  | nil => simp [mergedSize]
  | cons i l ih =>
    rw [List.map_cons,List.sum_cons,Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (groupScale_le n i)) ih

theorem tupleQuery_le {i : ℕ} (hi : i ∈ tupleQueries n) :
    i ≤ tupleBound k (totalSize n) := by
  let N := planSize n
  let S := scaleBound k (totalSize n)
  let M := S * totalSize n + S
  let t := 2*(N*N)+1
  let T := 2*(M*M)+1
  have hn : N ≤ M := (planSize_le n).trans (Nat.le_add_right _ _)
  have ht : t ≤ T := Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul hn hn)) _
  have hN : t*N ≤ T*M := Nat.mul_le_mul ht hn
  have hl : ∀ d ∈ dilate t (planMarks k (tagsFor n)), d ≤ T*M := by
    intro d hd
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hd
    exact Nat.mul_le_mul ht ((planMarks_le n x hx).trans (Nat.le_add_left _ _))
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp hi
  have hc : j.val ≤ T*M := (Nat.le_of_lt_succ j.isLt).trans
    (hn.trans (Nat.le_mul_of_pos_left M (by unfold T; omega)))
  exact (query_le hN hc hl hj).trans (le_envelope (by
    rw [dilate,List.length_map]; exact planMarks_length _ _) _)

theorem tupleQuery_card : (tupleQueries n).card ≤ tupleBound k (totalSize n) + 1 := by
  rw [← card_range (tupleBound k (totalSize n) + 1)]
  exact card_le_card fun _ hi => mem_range.mpr (Nat.lt_succ_of_le (tupleQuery_le n hi))

end GraphCounts.Decode

namespace GraphCounts.Decode
open Finset Mark.Joint

def answerBudget (k r : ℕ) := (tupleBound k r + 1) * (tupleBound k r ^ 2 + 1)

theorem answerBudget_poly (k : ℕ) : NatPolynomial (answerBudget k) :=
  ((tupleBound_poly k).add (.const 1)).mul ((tupleBound_poly k).square.add (.const 1))

theorem tupleAnswer_bits {k : ℕ} (n : Fin k → ℕ) :
    ∑ i ∈ tupleQueries n, (a i).size ≤ answerBudget k (totalSize n) := by
  let b := tupleBound k (totalSize n)
  have h (i : ℕ) (hi : i ∈ tupleQueries n) : (a i).size ≤ b^2 + 1 := by
    apply Nat.size_le.mpr
    apply lt_of_le_of_lt (count_upper i)
    apply Nat.pow_lt_pow_right (by decide : 1 < 2)
    rw [sq]
    exact Nat.lt_succ_of_le (Mark.choose_bits (tupleQuery_le n hi))
  apply (sum_le_sum h).trans
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (tupleQuery_card n)

end GraphCounts.Decode
