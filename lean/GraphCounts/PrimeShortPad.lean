import GraphCounts.PrimePairPack

/-! Two lengths among 1,2,3 lie on a common side of any cut.
With an even weight to compensate, we can keep the number of
padding cycles constant across every column. -/
namespace GraphCounts.BitLayer.OnePass.Cut

def CanPad (n : ℕ) (J : List ℕ) :=
  ∃ r : ℕ, ∀ s : ℕ, 4*s ≤ n → 2 ∣ s →
    ∃ L : List ℕ, L.length = r ∧ s+L.sum = n ∧
      ∀ x ∈ L, x ∈ J ∧ 1 ≤ x ∧ x ≤ 3

theorem pad_pair {n r s i j a b : ℕ} {J : List ℕ} (l : i ∈ J) (u : j ∈ J)
    (v : 1 ≤ i ∧ i ≤ 3) (w : 1 ≤ j ∧ j ≤ 3) (c : a+b = r)
    (z : s+(a*i+b*j) = n) :
    ∃ L : List ℕ, L.length = r ∧ s+L.sum = n ∧
      ∀ x ∈ L, x ∈ J ∧ 1 ≤ x ∧ x ≤ 3 := by
  refine ⟨List.replicate a i ++ List.replicate b j,by simp [c],
    by simpa only [List.sum_append,List.sum_replicate_nat] using z,?_⟩
  intro x hx
  rcases List.mem_append.mp hx with h|h
  · rw [(List.mem_replicate.mp h).2]
    exact ⟨l,v⟩
  · rw [(List.mem_replicate.mp h).2]
    exact ⟨u,w⟩

theorem pad_options {n : ℕ} {J : List ℕ} (h : 24 ≤ n)
    (v : (1 ∈ J ∧ 2 ∈ J) ∨ (1 ∈ J ∧ 3 ∈ J) ∨ (2 ∈ J ∧ 3 ∈ J)) : CanPad n J := by
  rcases v with ⟨l,u⟩|⟨l,u⟩|⟨l,u⟩
  · let r := (n+1)/2
    refine ⟨r,fun s hs _ => ?_⟩
    apply pad_pair (a := 2*r+s-n) (b := n-s-r) l u (by decide) (by decide) <;>
      unfold r <;> omega
  · let r := n-2*(n/4)
    refine ⟨r,fun s hs he => ?_⟩
    apply pad_pair (a := r+s/2-n/4) (b := n/4-s/2) l u (by decide) (by decide) <;>
      unfold r <;> omega
  · let r := (n+2)/3
    refine ⟨r,fun s hs _ => ?_⟩
    apply pad_pair (a := 3*r+s-n) (b := n-s-2*r) l u (by decide) (by decide) <;>
      unfold r <;> omega

theorem padding_side {n : ℕ} {P J : List ℕ} (h : 24 ≤ n)
    (l : 1 ∈ P ++ J) (u : 2 ∈ P ++ J) (v : 3 ∈ P ++ J) :
    CanPad n P ∨ CanPad n J := by
  simp only [List.mem_append] at l u v
  by_cases y : CanPad n P
  · exact .inl y
  right
  apply pad_options h
  have z : ¬ ((1 ∈ P ∧ 2 ∈ P) ∨ (1 ∈ P ∧ 3 ∈ P) ∨ (2 ∈ P ∧ 3 ∈ P)) :=
    fun b => y (pad_options h b)
  tauto

end GraphCounts.BitLayer.OnePass.Cut
