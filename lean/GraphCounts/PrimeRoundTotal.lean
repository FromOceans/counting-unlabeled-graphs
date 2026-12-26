import GraphCounts.PrimeRoundEnergy

/-! Keep within-length terms exactly, even at lengths above the cutoff.
Together, truncation and rounding cost at most 3n²/(8u) bits. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


def attach (x : ℕ → ℕ) (L : List ℕ) : List ℕ → List ℕ
  | [] => L
  | i::I => List.replicate (x i) i ++ attach x L I

def separateEnergy (x : ℕ → ℕ) (I : List ℕ) :=
  (I.map (fun i => energy (List.replicate (x i) i))).sum

variable {x : ℕ → ℕ} {I L : List ℕ} {S n u : ℕ} {t : SplitTree}

theorem long_loss (x : ℕ → ℕ) (L : List ℕ) (pos : ∀ i ∈ L, 0 < i) (b : ∀ i ∈ I, S < i) :
    separateEnergy x I + energy L ≤ energy (attach x L I) ∧
    2*S*energy (attach x L I) + L.sum^2 ≤
      2*S*(separateEnergy x I + energy L) + (attach x L I).sum^2 := by
  induction I with
  | nil => simp [attach,separateEnergy]
  | cons i I ih =>
    obtain ⟨h,y⟩ := List.forall_mem_cons.mp b
    obtain ⟨a,c⟩ := ih y
    let R := attach x L I
    have ok : ∀ j ∈ R, 0 < j := by
      have aux (D : List ℕ) (z : ∀ j ∈ D, S < j) : ∀ j ∈ attach x L D, 0 < j := by
        induction D with
        | nil => exact pos
        | cons m D k =>
          obtain ⟨p,q⟩ := List.forall_mem_cons.mp z
          intro j hj
          rcases List.mem_append.mp hj with f|f
          · rw [(List.mem_replicate.mp f).2]; omega
          · exact k q j f
      exact aux I y
    have g : G (List.replicate (x i) i) R = x i * F i R := by simp [G]
    have w : S*G (List.replicate (x i) i) R ≤ (x i*i)*R.sum := by
      rw [g,mul_left_comm, mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul h.le (F_bounds i R (by omega) ok).2)
    rw [attach,energy_join,List.sum_append,List.sum_replicate_nat]
    rw [show separateEnergy x (i::I) = energy (List.replicate (x i) i)+separateEnergy x I by
      simp [separateEnergy]]
    unfold R at w
    exact ⟨by omega,by nlinarith only [c,w,Nat.zero_le ((x i*i)^2)]⟩

theorem label_bounds (h : Admissible S t) : ∀ i ∈ labels t, 0 < i ∧ i ≤ S := by
  induction t with
  | tip i => simpa [labels] using h
  | fork g p l r a b =>
    obtain ⟨_,_,_,_,hl,hr⟩ := h
    intro i hi
    exact (List.mem_append.mp hi).elim (a hl i) (b hr i)

def estimateTotal (n u : ℕ) (x : ℕ → ℕ) (t : SplitTree) (I : List ℕ) :=
  separateEnergy x I + estimateAt n u x t

theorem total_error (h : Admissible (2*u) t) (l : (labels t).length ≤ 2*u)
    (b : ∀ i ∈ I, 2*u < i) (s : (attach x (expandAt x t) I).sum = n) :
    let E := energy (attach x (expandAt x t) I)
    let Y := estimateTotal n u x t I
    Y ≤ E ∧ 8*u*E ≤ 8*u*Y+3*n^2 := by
  have e (D : List ℕ) : (expandAt x t).sum ≤ (attach x (expandAt x t) D).sum := by
    induction D with
    | nil => exact le_rfl
    | cons i D a =>
      rw [attach,List.sum_append]
      exact a.trans (Nat.le_add_left _ _)
  obtain ⟨a,c⟩ := retained_error h l ((e I).trans s.le)
  obtain ⟨d,f⟩ := long_loss x (expandAt x t)
    (fun i hi => (label_bounds h _ (expand_support x t _ hi)).1) b
  rw [s] at f
  dsimp only [estimateTotal]
  exact ⟨(Nat.add_le_add_left a _).trans d,
    by nlinarith only [c,f,Nat.zero_le ((expandAt x t).sum^2)]⟩

end
end GraphCounts.BitLayer.OnePass.Cut
