import GraphCounts.TableWork

/-! Compose list construction bounds. The dependent product charges the
construction of each coordinate list once, as well as all intermediate tables. -/
namespace GraphCounts.Enumeration
open Mark.Joint

structure Built (α : Type) where
  out : Enumeration α
  work : ℕ

namespace Built
variable {α β : Type} {x y : ℕ}

def Fits (a : Built α) (r : ℕ) :=
  0 < a.out.data.length ∧ a.out.data.length ≤ r ∧ a.work ≤ r

def digits (k : ℕ) : Built (Fin k) := ⟨fin k,k⟩

theorem digits_fit {k : ℕ} (hk : 0 < k) (h : k ≤ x) : (digits k).Fits x := by
  simp only [Fits,digits,length,Fintype.card_fin]
  exact ⟨hk,h,h⟩

def cross (a : Built α) (b : Built β) : Built (α × β) :=
  ⟨a.out.prod b.out,a.work+b.work+a.out.data.length+2*(a.out.prod b.out).data.length⟩

def crossCap (x y : ℕ) := x+y+x+2*(x*y)

theorem cross_poly {p q : ℕ → ℕ} (a : NatPolynomial p) (b : NatPolynomial q) :
    NatPolynomial (fun r => crossCap (p r) (q r)) :=
  ((a.add b).add a).add ((NatPolynomial.const 2).mul (a.mul b))

theorem Fits.cross {a : Built α} {b : Built β} (ha : a.Fits x) (hb : b.Fits y) :
    (a.cross b).Fits (crossCap x y) := by
  have len (l : List α) (m : List β) : (l.product m).length = l.length*m.length :=
    List.length_product l m
  simp only [Fits,Built.cross,prod,len,crossCap]
  obtain ⟨u,h,k⟩ := ha
  obtain ⟨v,g,t⟩ := hb
  have := Nat.mul_le_mul h g
  exact ⟨Nat.mul_pos u v,by omega,by omega⟩

variable [DecidableEq α] {F : α → Type}

def grid (a : Enumeration α) (g : ∀ i, Built (F i)) : Built (∀ i, F i) :=
  ⟨a.pi (fun i => (g i).out),(a.data.map (fun i => (g i).work)).sum +
    piWork a (fun i => (g i).out)⟩

def gridCap (k x : ℕ) := k*x + ((k+1)*(1+3*x^k)+x^k)

theorem grid_poly {p : ℕ → ℕ} (k : ℕ) (h : NatPolynomial p) :
    NatPolynomial (fun r => gridCap k (p r)) :=
  ((NatPolynomial.const k).mul h).add (((NatPolynomial.const (k+1)).mul
    ((NatPolynomial.const 1).add ((NatPolynomial.const 3).mul (h.pow k)))).add (h.pow k))

theorem tail_bounds (g : ∀ i, Built (F i)) (h : ∀ i, (g i).Fits x)
    (l : List α) :
    (tables (fun i => (g i).out.data) l).length ≤ x^l.length ∧
    (l.map (fun i => (g i).work)).sum ≤ l.length*x := by
  induction l with
  | nil => simp [tables]
  | cons i l ih =>
    rw [table_cons,List.length_cons,pow_succ',List.map_cons,List.sum_cons,Nat.succ_mul,add_comm]
    exact ⟨Nat.mul_le_mul (h i).2.1 ih.1,Nat.add_le_add ih.2 (h i).2.2⟩

theorem grid_fit {k : ℕ} {a : Enumeration α} {g : ∀ i, Built (F i)}
    (ha : a.data.length ≤ k) (hx : 0 < x) (h : ∀ i, (g i).Fits x) :
    (grid a g).Fits (gridCap k x) := by
  obtain ⟨b,c⟩ := tail_bounds g h a.data
  have e : (a.pi (fun i => (g i).out)).data.length ≤ x^k := by
    simp only [pi,List.length_map]
    exact b.trans (Nat.pow_le_pow_right hx ha)
  refine ⟨?_,e.trans (by unfold gridCap; omega),?_⟩
  · simp only [grid,pi,List.length_map]
    exact table_positive _ (fun i => (h i).1) _
  · apply Nat.add_le_add (c.trans (Nat.mul_le_mul_right x ha))
    apply (pi_le _ _ (fun i => (h i).1)).trans
    exact Nat.add_le_add (Nat.mul_le_mul (Nat.add_le_add_right ha 1)
      (Nat.add_le_add_left (Nat.mul_le_mul_left 3 e) 1)) e

end Built
end GraphCounts.Enumeration
