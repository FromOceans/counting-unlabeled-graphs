import GraphCounts.DenseStart

/-! Existence of one placement for all layers, with no gaps or
repetitions above the cutover. The chosen tilings are noncomputable. -/
namespace GraphCounts.BitLayer.Compact.Dense
open Finset Triangle
open scoped Classical

variable {D d m N : ℕ}

noncomputable def plan (p : 2^24 ≤ D) (e : D ≤ d) : Tiling d (start D d) :=
  Classical.choice (tile (p.trans e) _)

noncomputable def order (p : 2^24 ≤ D) (c : Cell d) :=
  if e : D ≤ d then (plan p e).addr c else early c

theorem order_bounds (p : 2^24 ≤ D) (c : Cell d) :
    start D d ≤ order p c ∧ order p c < start D (d+1) := by
  rw [order]
  split
  · rename_i e
    rw [start_step e]
    exact (plan p e).addr_bounds c
  · rename_i e
    rw [start_small (by omega),start_small (by omega)]
    exact early_limits c

theorem order_inj (p : 2^24 ≤ D) (d : ℕ) : Function.Injective (order p (d := d)) := by
  intro i j h
  by_cases e : D ≤ d
  · rw [order,order,dif_pos e,dif_pos e] at h
    exact (plan p e).addr_inj h
  · rw [order,order,dif_neg e,dif_neg e] at h
    exact early_inj d h

theorem informative (p : 2^24 ≤ D) (d : ℕ) : Informative (order p (d := d)) := by
  by_cases e : D ≤ d
  · have h : order p (d := d) = (plan p e).addr := funext fun _ => dif_pos e
    rw [h]
    exact (plan p e).info (start_bounds p d).1
  · have h : order p (d := d) = early := funext fun _ => dif_neg e
    rw [h]
    exact early_info d

theorem same_layer (p : 2^24 ≤ D) {e : ℕ} {c : Cell d} {b : Cell e}
    (l : order p c = order p b) : d = e := by
  have a := order_bounds p c
  have f := order_bounds p b
  rcases lt_trichotomy d e with u|u|u
  · have : start D (d+1) ≤ start D e := (increasing p).monotone u
    omega
  · exact u
  · have : start D (e+1) ≤ start D d := (increasing p).monotone u
    omega

abbrev Probe (m : ℕ) := (j : Fin m) × Cell j.val

noncomputable def addr (p : 2^24 ≤ D) (q : Probe m) := order p q.2

theorem probe_card (m : ℕ) : Fintype.card (Probe m) = total m := by
  simp only [Probe,Cell,Fintype.card_sigma,Fintype.card_fin,row_area]
  exact Fin.sum_univ_eq_sum_range bits m

theorem addr_inj (p : 2^24 ≤ D) (m : ℕ) : Function.Injective (addr p (m := m)) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ e
  change order p a = order p b at e
  obtain rfl : i = j := Fin.ext (same_layer p e)
  rw [order_inj p _ e]

theorem addr_lt (p : 2^24 ≤ D) (q : Probe m) : addr p q < start D m :=
  (order_bounds p q.2).2.trans_le ((increasing p).monotone q.1.isLt)

theorem hit (p : 2^24 ≤ D) (l : base D ≤ N) (b : N < start D m) :
    ∃! q : Probe m, addr p q = N := by
  have u : start D D ≤ N := by rw [start_small le_rfl]; exact l
  have v : D < m := (increasing p).lt_iff_lt.mp (u.trans_lt b)
  let s := (range m).filter (fun i => start D i ≤ N)
  have h : D ∈ s := mem_filter.mpr ⟨mem_range.mpr v,u⟩
  let j := s.max' ⟨_,h⟩
  have e : D ≤ j := le_max' _ _ h
  have g : j ∈ s := max'_mem _ _
  have r := mem_range.mp (mem_filter.mp g).1
  have w : N < start D (j+1) := by
    by_contra! k
    have z : j+1 < m := (increasing p).lt_iff_lt.mp (k.trans_lt b)
    have q : j+1 ≤ j := le_max' s _ (mem_filter.mpr ⟨mem_range.mpr z,k⟩)
    omega
  rw [start_step e] at w
  obtain ⟨c,f,_⟩ := (plan p e).covers_order (mem_filter.mp g).2 w
  let q : Probe m := ⟨⟨j,r⟩,c⟩
  have t : addr p q = N := by change order p c = N; rw [order,dif_pos e,f]
  exact ⟨q,t,fun i z => addr_inj p _ (z.trans t.symm)⟩

theorem exact_prefix (p : 2^24 ≤ D) (b : D ≤ m) :
    (start D m = total m + overhead D) ∧
    (∀ q : Probe m, addr p q < total m + overhead D) ∧
    (∀ N, base D ≤ N → N < total m + overhead D → ∃! q : Probe m, addr p q = N) := by
  have e : start D m = total m + overhead D := if_neg (by omega)
  exact ⟨e,fun q => (addr_lt p q).trans_eq e,fun _ l u => hit p l (u.trans_eq e.symm)⟩

end GraphCounts.BitLayer.Compact.Dense
