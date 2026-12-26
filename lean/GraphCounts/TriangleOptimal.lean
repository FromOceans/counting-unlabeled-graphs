import GraphCounts.TriangleDecode

/-! The exact finite query bound in the independent-column model.
A transcript lists one parity observation per free coefficient bit.
All observations in the transcript use different orders. -/
namespace GraphCounts.BitLayer.Triangle
open Finset
open Taper (zeros evaluate col)

abbrev Ticket (m : ℕ) := (d : Fin m) × (i : Fin d.val) × Fin (width d.val i.val)

theorem ticket_card (m : ℕ) : Fintype.card (Ticket m) = total m := by
  simp only [Ticket,Fintype.card_sigma,Fintype.card_fin]
  simp only [Fin.sum_univ_eq_sum_range (width _)]
  exact Fin.sum_univ_eq_sum_range bits m

variable {m : ℕ}

def level (q : Ticket m) := zeros q.1.val q.2.1.val + q.2.2.val
def order (q : Ticket m) := sample q.1.val q.2.1.val (level q)

theorem valid (q : Ticket m) : active q.1.val q.2.1.val (level q) := by
  have u := q.2.2.isLt
  unfold active level
  unfold width at u
  omega

theorem order_inj (m : ℕ) : Function.Injective (order (m := m)) := by
  rintro ⟨d,i,h⟩ ⟨e,j,k⟩ z
  obtain ⟨a,b,c⟩ := distinct i.isLt (valid (m := m) ⟨d,i,h⟩).2
    j.isLt (valid (m := m) ⟨e,j,k⟩).2 z
  obtain rfl := Fin.ext a
  obtain rfl := Fin.ext b
  have t : h = k := Fin.ext (Nat.add_left_cancel c)
  rw [t]

def observe (x : Family m) (q : Ticket m) : Bool :=
  decide (bit (evaluate q.1.val (order q) (unpack (x q.1))) (level q) = 1)

def source (d : ℕ) (v : ℕ → ℕ) (N : ℕ) :=
  bit (evaluate d N v) (N / stride d - page d)

theorem agrees_source (d : ℕ) (v : ℕ → ℕ) : Agrees d v (source d v) := by
  intro i b h _
  rw [source,sample,Nat.add_mul_div_right _ _ (show 0 < stride d from Nat.two_pow_pos _),
    Nat.div_eq_of_lt (col_lt b),zero_add,Nat.add_sub_cancel_left]

theorem observe_inj (m : ℕ) : Function.Injective (observe (m := m)) := by
  intro x y e
  funext d
  let o := source d (unpack (x d))
  have a : Agrees d (unpack (x d)) o := agrees_source _ _
  have b : Agrees d (unpack (y d)) o := by
    intro i hi h u
    rw [a i hi h u]
    have k : h - zeros d i < width d i := by unfold width; unfold active at u; omega
    let q : Ticket m := ⟨d,⟨i,hi⟩,⟨_,k⟩⟩
    have w : level q = h := Nat.add_sub_of_le u.1
    have r := congrFun e q
    simp only [observe,order,w,decide_eq_decide] at r
    change (bit (evaluate d (sample d i h) (unpack (x d))) h = 1 ↔
      bit (evaluate d (sample d i h) (unpack (y d))) h = 1) at r
    unfold bit at r ⊢
    omega
  apply unpack_inj
  intro i hi
  exact (row_ok (fits_unpack _) a hi).symm.trans (row_ok (fits_unpack _) b hi)

theorem optimal (m : ℕ) :
    Function.Injective (order (m := m)) ∧ Function.Injective (observe (m := m)) ∧
    ∀ q, ∀ f : Family m → Fin q → Bool, Function.Injective f → Fintype.card (Ticket m) ≤ q := by
  refine ⟨order_inj m,observe_inj m,?_⟩
  rw [ticket_card]
  exact fun _ => lower

end GraphCounts.BitLayer.Triangle
