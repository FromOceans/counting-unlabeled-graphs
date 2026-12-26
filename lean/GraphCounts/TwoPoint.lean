import GraphCounts.GcdGram

/-! Duality for a single moment. A linear test on a list with zero
total weight is controlled by tests on singletons and straddling pairs. -/
namespace GraphCounts.BitLayer.Extremal

theorem max_slope (w f : ℕ → ℤ) (L : List ℕ) (a : ∃ x ∈ L, 0 < w x) :
    ∃ y ∈ L, 0 < w y ∧ ∀ x ∈ L, 0 < w x → w y*f x ≤ w x*f y := by
  induction L with
  | nil => simp at a
  | cons z L ih =>
    by_cases h : ∃ x ∈ L, 0 < w x
    · obtain ⟨y,hy,b,t⟩ := ih h
      by_cases e : 0 < w z ∧ w z*f y ≤ w y*f z
      · refine ⟨z,by simp,e.1,?_⟩
        intro x hx u
        rcases List.mem_cons.mp hx with rfl|m
        · exact le_rfl
        · apply le_of_mul_le_mul_left _ b
          nlinarith only [mul_le_mul_of_nonneg_left (t x m u) e.1.le,
            mul_le_mul_of_nonneg_left e.2 u.le]
      · refine ⟨y,List.mem_cons_of_mem _ hy,b,?_⟩
        intro x hx u
        rcases List.mem_cons.mp hx with rfl|m
        · exact le_of_not_ge (fun i => e ⟨u,i⟩)
        · exact t x m u
    · obtain ⟨x,hx,u⟩ := a
      rcases List.mem_cons.mp hx with rfl|m
      · refine ⟨x,by simp,u,?_⟩
        intro y hy j
        rcases List.mem_cons.mp hy with rfl|m
        · exact le_rfl
        · exact (h ⟨y,m,j⟩).elim
      · exact (h ⟨x,m,u⟩).elim

theorem linear_test (w f : ℕ → ℤ) (L : List ℕ) (s : (L.map w).sum = 0)
    (single : ∀ x ∈ L, w x = 0 → f x ≤ 0)
    (pair : ∀ x ∈ L, ∀ y ∈ L, w x < 0 → 0 < w y → w y*f x ≤ w x*f y) :
    (L.map f).sum ≤ 0 := by
  by_cases h : ∃ x ∈ L, 0 < w x
  · obtain ⟨y,hy,b,t⟩ := max_slope w f L h
    have u (R : List ℕ) (a : ∀ x ∈ R, x ∈ L) :
        w y * (R.map f).sum ≤ (R.map w).sum * f y := by
      induction R with
      | nil => simp
      | cons x R ih =>
        obtain ⟨hx,ht⟩ := List.forall_mem_cons.mp a
        rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,mul_add,add_mul]
        refine add_le_add ?_ (ih ht)
        rcases lt_trichotomy (w x) 0 with l|l|l
        · exact pair x hx y hy l b
        · rw [l,zero_mul]
          exact mul_nonpos_of_nonneg_of_nonpos b.le (single x hx l)
        · exact t x hx l
    have v := u L (fun _ i => i)
    rw [s,zero_mul] at v
    exact le_of_mul_le_mul_left (by simpa using v : w y * (L.map f).sum ≤ w y * 0) b
  · push_neg at h
    have u (R : List ℕ) (a : ∀ x ∈ R, x ∈ L) :
        (R.map w).sum ≤ 0 ∧ ((R.map w).sum = 0 → (R.map f).sum ≤ 0) := by
      induction R with
      | nil => simp
      | cons x R ih =>
        obtain ⟨hx,ht⟩ := List.forall_mem_cons.mp a
        have ⟨v,r⟩ := ih ht
        have := h x hx
        rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
        refine ⟨by omega,fun e => ?_⟩
        have i := single x hx (by omega)
        have j := r (by omega)
        omega
    exact (u L (fun _ i => i)).2 s

theorem strict_test (w f : ℕ → ℤ) (L : List ℕ) (s : (L.map w).sum = 0)
    (b : 0 < L.length) (D : ℤ) (hd : 0 < D)
    (bound : ∀ x ∈ L, ∀ y ∈ L, w y - w x ≤ D)
    (single : ∀ x ∈ L, w x = 0 → f x < 0)
    (pair : ∀ x ∈ L, ∀ y ∈ L, w x < 0 → 0 < w y → w y*f x < w x*f y) :
    (L.map f).sum < 0 := by
  let g := fun x => D*f x + 1
  have e : (L.map g).sum ≤ 0 := by
    apply linear_test w g L s
    · intro x hx v
      have t := mul_neg_of_pos_of_neg hd (single x hx v)
      unfold g
      omega
    · intro x hx y hy l r
      have a : w y*f x+1 ≤ w x*f y := by have := pair x hx y hy l r; omega
      unfold g
      nlinarith only [bound x hx y hy,mul_le_mul_of_nonneg_left a hd.le]
  have aux (R : List ℕ) : (R.map g).sum = D*(R.map f).sum + R.length := by
    induction R with
    | nil => simp
    | cons x R ih =>
      rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,List.length_cons,ih]
      unfold g
      push_cast
      ring
  rw [aux] at e
  by_contra! t
  have := mul_nonneg hd.le t
  omega

end GraphCounts.BitLayer.Extremal
