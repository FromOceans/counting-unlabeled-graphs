import GraphCounts.PrimeShiftScale

/-! Replicate each legal rectangle by disjoint translations. An
approximation that vanishes off the slice pays for all copies. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


variable {P J : List ℕ} {e m n w q : ℕ}

theorem supported_small (x : SmallCut e n P J w) {I K : Type} [Fintype I] [Fintype K]
    (L : I → List ℕ) (R : K → List ℕ)
    (l : ∀ i, Supported P (L i) ∧ (L i).sum ≤ n)
    (r : ∀ j, Supported J (R j) ∧ (R j).sum ≤ n) :
    ∃ F : Matrix I K ℚ, F.rank ≤ w ∧ ∀ i j, Near e (tensor n (L i) (R j)) (F i j) := by
  obtain ⟨A,b,h⟩ := x
  have pack {D E : List ℕ} (a : Supported D E ∧ E.sum ≤ n) :
      (E : Histogram) ∈ available n D :=
    available_iff.mpr ⟨by simpa using a.2,fun i hi => a.1 i (Multiset.mem_coe.mp hi)⟩
  let f := fun i => (⟨_,pack (l i)⟩ : ↥(available n P))
  let g := fun j => (⟨_,pack (r j)⟩ : ↥(available n J))
  refine ⟨A.submatrix f g,(rank_restrict A f g).trans b,?_⟩
  intro i j
  have z : flat n P J (f i) (g j) = tensor n (L i) (R j) := as_list _ _ _
  rw [← z]
  exact h _ _

structure Shifts (P J : List ℕ) (m n q : ℕ) where
  a : Fin q → List ℕ
  b : Fin q → List ℕ
  left : ∀ k, Supported P (a k)
  right : ∀ k, Supported J (b k)
  weight : ∀ k, m+(a k).sum+(b k).sum = n
  unique : Function.Injective (fun k => (a k).sum)

theorem translated_block {I K : Type} [Fintype I] [Fintype K] {s t : ℕ}
    (x : SmallCut e n P J w) (d : P.Disjoint J) (v : 0 < q) (p : Shifts P J m n q)
    (L : I → List ℕ) (R : K → List ℕ)
    (l : ∀ i, Supported P (L i) ∧ (L i).sum = s)
    (r : ∀ j, Supported J (R j) ∧ (R j).sum = t) (st : s+t = m) :
    ∃ U : I → Fin (w/q) → ℚ, ∃ V : K → Fin (w/q) → ℚ, ∀ i j,
      Near e (tensor m (L i) (R j)) (∑ k, U i k * V j k) := by
  let C := fun z : Fin q × I => p.a z.1 ++ L z.2
  let D := fun z : Fin q × K => p.b z.1 ++ R z.2
  have c (z) : Supported P (C z) ∧ (C z).sum ≤ n := by
    refine ⟨(p.left _).append (l _).1,?_⟩
    unfold C
    rw [List.sum_append,(l _).2]
    have := p.weight z.1
    omega
  have f (z) : Supported J (D z) ∧ (D z).sum ≤ n := by
    refine ⟨(p.right _).append (r _).1,?_⟩
    unfold D
    rw [List.sum_append,(r _).2]
    have := p.weight z.1
    omega
  obtain ⟨A,b,h⟩ := supported_small x C D c f
  have off (i j : Fin q) (ne : i ≠ j) (u : I) (z : K) : A (i,u) (j,z) = 0 := by
    have y : (p.a i).sum ≠ (p.a j).sum := fun a => ne (p.unique a)
    have g := p.weight j
    have o : (C (i,u) ++ D (j,z)).sum ≠ n := by
      simp only [C,D,List.sum_append,(l u).2,(r z).2]
      omega
    have a := (h (i,u) (j,z)).2
    rw [tensor,if_neg o,mul_zero] at a
    exact abs_nonpos_iff.mp a
  obtain ⟨k,bk⟩ := sector_small v A b off
  obtain ⟨U,V,z⟩ := rank_factors _ bk
  let F := fun i => shiftRow m n (p.a k) (p.b k) (L i)
  let G := fun j => shiftCol (p.a k) (p.b k) (R j)
  refine ⟨fun i a => F i * U i a,fun j a => G j * V j a,?_⟩
  intro i j
  have g : 0 ≤ F i * G j := by unfold F G shiftRow shiftCol; positivity
  have a := near_scale (h (k,i) (k,j)) g
  have y : F i * G j * tensor n (C (k,i)) (D (k,j)) = tensor m (L i) (R j) :=
    shift_value d (l i).1 (r j).1 (p.left k) (p.right k)
      (by rw [(l i).2,(r j).2,st]) (p.weight k)
  rw [y,show A (k,i) (k,j) = _ from z i j,mul_sum] at a
  convert a using 1
  apply sum_congr rfl
  intro a _
  ring

end
end GraphCounts.BitLayer.OnePass.Cut
