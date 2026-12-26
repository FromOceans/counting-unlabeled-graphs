import GraphCounts.SparseDigit

namespace GraphCounts.BitLayer.Sparse
variable {I : Type}

/-- Search the digits in increasing order and use the first available index. -/
def search (is : List I) (v : I → ℕ) : ℕ → Option (ℕ × I)
  | 0 => none
  | t+1 => (search is v t).or ((is.find? fun i => bit (v i) t != 0).map fun i => (t,i))

variable {is : List I} {v : I → ℕ} {t j : ℕ} {p : I}

theorem search_none (h : search is v t = none) :
    ∀ i ∈ is, v i % 2^t = 0 := by
  induction t with
  | zero => simp [Nat.mod_one]
  | succ t ih =>
    rw [search] at h
    cases e : search is v t with
    | some a => simp [e] at h
    | none =>
      simp [e,List.find?_eq_none] at h
      intro i hi
      rw [← join_bit,ih e i hi,h i hi,mul_zero,add_zero]

theorem search_some (h : search is v t = some (j,p)) :
    j < t ∧ p ∈ is ∧ v p % 2^(j+1) = 2^j ∧
      ∀ i ∈ is, v i % 2^(j+1) = 0 ∨ v i % 2^(j+1) = 2^j := by
  induction t with
  | zero => simp [search] at h
  | succ t ih =>
    rw [search] at h
    cases e : search is v t with
    | some a =>
      simp [e] at h
      subst a
      obtain ⟨lt,u⟩ := ih e
      exact ⟨by omega,u⟩
    | none =>
      cases b : is.find? (fun i => bit (v i) t != 0) with
      | none => simp [e,b] at h
      | some a =>
        simp [e,b] at h
        obtain ⟨rfl,rfl⟩ := h
        have ha := List.mem_of_find?_eq_some b
        have hb := List.find?_some b
        simp at hb
        have bits (i : I) : bit (v i) t = 0 ∨ bit (v i) t = 1 := by unfold bit; omega
        refine ⟨by omega,ha,?_,?_⟩
        · rw [← join_bit,search_none e _ ha,(bits a).resolve_left hb,mul_one,zero_add]
        intro i hi
        rw [← join_bit,search_none e _ hi,zero_add]
        rcases bits i with u|u <;> simp [u]

end GraphCounts.BitLayer.Sparse
