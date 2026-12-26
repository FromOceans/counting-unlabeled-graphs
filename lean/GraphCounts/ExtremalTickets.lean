import GraphCounts.ExtremalAlgorithm

/-! A ticket names a free bit in the intersection of the triangular
and extremal windows. Truncated subtraction also covers empty intervals. -/
namespace GraphCounts.BitLayer.Extremal
open Finset
open Triangle (sample top active)

def lo (d i : ℕ) := max (Taper.zeros d i) (minExponent d (i+1))
def hi (d i : ℕ) := min (top d i) (cap d (i+1))
def width (d i : ℕ) := hi d i - lo d i
def bits (d : ℕ) := ∑ i ∈ range d, width d i
def total (m : ℕ) := ∑ d ∈ range m, bits d

theorem total_le (m : ℕ) : total m ≤ Triangle.total m := by
  apply sum_le_sum
  intro d _
  apply sum_le_sum
  intro i _
  unfold width hi lo Triangle.width
  omega

abbrev Ticket (m : ℕ) := (d : Fin m) × (i : Fin d.val) × Fin (width d.val i.val)

theorem ticket_card (m : ℕ) : Fintype.card (Ticket m) = total m := by
  simp only [Ticket,Fintype.card_sigma,Fintype.card_fin]
  simp only [Fin.sum_univ_eq_sum_range (width _)]
  exact Fin.sum_univ_eq_sum_range bits m

variable {m : ℕ}

def level (q : Ticket m) := lo q.1.val q.2.1.val + q.2.2.val
def order (q : Ticket m) := sample q.1.val q.2.1.val (level q)

theorem valid (q : Ticket m) :
    active q.1.val q.2.1.val (level q) ∧
    minExponent q.1.val (q.2.1.val+1) ≤ level q ∧
    level q < cap q.1.val (q.2.1.val+1) := by
  have u := q.2.2.isLt
  unfold active level lo
  unfold width hi lo at u
  omega

theorem order_inj (m : ℕ) : Function.Injective (order (m := m)) := by
  rintro ⟨d,i,h⟩ ⟨e,j,k⟩ z
  obtain ⟨a,b,c⟩ := Triangle.distinct i.isLt (valid (m := m) ⟨d,i,h⟩).1.2
    j.isLt (valid (m := m) ⟨e,j,k⟩).1.2 z
  obtain rfl := Fin.ext a
  obtain rfl := Fin.ext b
  have t : h = k := Fin.ext (Nat.add_left_cancel c)
  rw [t]

theorem order_iff {n N : ℕ} : Needed minExponent cap n N ↔
    ∃ q : Ticket (n+1), order q = N := by
  constructor
  · rintro ⟨d,a,i,b,h,u,v,t,rfl⟩
    have l : lo d i ≤ h := max_le u.1 v
    have r : h < hi d i := lt_min u.2 t
    have g : h-lo d i < width d i := by unfold width; omega
    let q : Ticket (n+1) := ⟨⟨d,Nat.lt_succ_of_le a⟩,⟨i,b⟩,⟨_,g⟩⟩
    have j : level q = h := Nat.add_sub_of_le l
    exact ⟨q,by rw [order,j]⟩
  · rintro ⟨q,rfl⟩
    obtain ⟨u,v,t⟩ := valid q
    exact ⟨q.1.val,Nat.le_of_lt_succ q.1.isLt,q.2.1.val,q.2.1.isLt,level q,u,v,t,rfl⟩

theorem required_count (n : ℕ) :
    (univ.image (order (m := n+1))).card = total (n+1) := by
  rw [card_image_of_injective _ (order_inj _),card_univ,ticket_card]

theorem ticket_recovery {n : ℕ} {o : ℕ → ℕ}
    (g : ∀ q : Ticket (n+1), o (order q) = Triangle.query (order q)) :
    run n o = a n := by
  apply run_ok
  intro N h
  obtain ⟨q,rfl⟩ := order_iff.mp h
  exact g q

end GraphCounts.BitLayer.Extremal
