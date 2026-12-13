import GraphCounts.Tabulate

/-! Compile the linear forms and forward differences of Newton interpolation.
The binomial coefficients are literals fixed by the sample positions. -/
namespace GraphCounts.Register.Code
open Arithmetic
variable {ι : Type} {k : ℕ}

def linear (x : ℕ) (idx : ℕ → ℕ) (row : Fin k → ι) : ℕ → Code ι Unit
  | 0 => lit 0
  | i+1 =>
    let a := if h : i < k then get (row ⟨i,h⟩) else lit 0
    binary .add (linear x idx row i) (binary .mul (lit (fastChoose x (idx i))) a)

theorem linear_model (x : ℕ) (idx : ℕ → ℕ) (row : Fin k → ι) (v : ι → ℕ)
    (f : ℕ → ℕ) (hv : ∀ i, v (row i) = f i.val) (m : ℕ) (hm : m ≤ k) :
    (linear x idx row m).Models v ⟨(dot x idx f m).1,(dot x idx f m).2⟩ := by
  induction m with
  | zero => exact ⟨rfl,le_rfl⟩
  | succ i ih =>
    have hi : i < k := hm
    have a := ih (by omega)
    have u := a.val
    have w := a.work
    simp only at u w
    rw [linear,dif_pos hi,dot]
    constructor
    · simp only [binary_out,lit_out,get_out,hv,u,Event.out,Op.eval,choose_out]
    · simp only [binary_cost,binary_out,lit_out,lit_cost,get_cost,get_out,hv,u,Event.out,Op.eval,
        choose_out,zero_add]
      simp only [cost,List.map_cons,List.sum_cons,List.map_append,List.sum_append] at w ⊢
      omega

def forward (k : ℕ) : Code (Fin (k+1)) (Fin k) :=
  tab k fun i => binary .sub (get i.succ) (get i.castSucc)

theorem forward_val (f : ℕ → ℕ) (v : Fin (k+1) → ℕ) (hv : ∀ i, v i = f i.val) :
    ((forward k).run v).1 = fun i => cacheRow k (delta f) i.val := by
  rw [forward,tab_val]
  funext i
  rw [cacheRow_eq _ i.isLt,binary_out,get_out,get_out,hv,hv]
  rfl

theorem forward_cost (f : ℕ → ℕ) (v : Fin (k+1) → ℕ) (hv : ∀ i, v i = f i.val) :
    (forward k).costAt v = cost (differences f k) := by
  rw [forward,tab_cost,differences,← List.map_coe_finRange]
  simp only [binary_cost,get_out,get_cost,hv,zero_add,cost,List.map_map]
  exact ((Enumeration.fin k).sum (fun i =>
    (Event.mk .sub (f (i.val+1)) (f i.val)).cost)).symm

end GraphCounts.Register.Code
