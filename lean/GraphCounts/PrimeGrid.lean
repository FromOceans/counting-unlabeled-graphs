import GraphCounts.PrimePairPack

/-! Products of disjoint sets of primes, with a hybrid path between
each ordered pair of vertices. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset
open scoped Classical
variable {k W : ℕ}

abbrev Vertex (k : ℕ) := Fin k → ℕ
abbrev Axes (k : ℕ) := Fin k → Finset ℕ
def vertices (I : Axes k) := Fintype.piFinset I
def labelProd (x : Vertex k) := ∏ i, x i
def residualProd (i : Fin k) (x : Vertex k) := ∏ j ∈ univ.erase i, x j

structure PrimeBox (I : Axes k) (W : ℕ) : Prop where
  prime : ∀ i, ∀ a ∈ I i, Nat.Prime a
  unique : ∀ i j, ∀ a ∈ I i, a ∈ I j → i = j
  cap : ∀ x ∈ vertices I, labelProd x ≤ W

variable {I : Axes k} {x y : Vertex k}

theorem grid_label_inj (g : PrimeBox I W) (u : x ∈ vertices I) (v : y ∈ vertices I)
    (h : labelProd x = labelProd y) : x = y := by
  funext i
  have a := Fintype.mem_piFinset.mp u i
  have p := g.prime i _ a
  have d : x i ∣ labelProd y := by rw [← h]; exact dvd_prod_of_mem x (mem_univ _)
  obtain ⟨j,_,t⟩ := (Nat.prime_iff.mp p).dvd_finset_prod_iff y |>.mp d
  have b := Fintype.mem_piFinset.mp v j
  have e := (Nat.prime_dvd_prime_iff_eq p (g.prime j _ b)).mp t
  have l := g.unique i j _ a (e.symm ▸ b)
  subst j
  exact e

theorem residual_coprime (g : PrimeBox I W) (u : x ∈ vertices I)
    (i : Fin k) {a : ℕ} (h : a ∈ I i) : a.Coprime (residualProd i x) := by
  apply Nat.Coprime.prod_right
  intro j hj
  have b := Fintype.mem_piFinset.mp u j
  apply (Nat.coprime_primes (g.prime i _ h) (g.prime j _ b)).mpr
  exact fun e => (mem_erase.mp hj).1 (g.unique j i _ b (e ▸ h))

def hybrid (r : ℕ) (x y : Vertex k) : Vertex k :=
  fun j => if j.val < r then y j else x j

theorem hybrid_mem (u : x ∈ vertices I) (v : y ∈ vertices I) (r : ℕ) :
    hybrid r x y ∈ vertices I := by
  apply Fintype.mem_piFinset.mpr
  intro j
  unfold hybrid
  split
  · exact Fintype.mem_piFinset.mp v j
  · exact Fintype.mem_piFinset.mp u j

theorem hybrid_inv (r : ℕ) (x y : Vertex k) :
    hybrid r (hybrid r x y) (hybrid r y x) = x := by
  funext j
  by_cases h : j.val < r <;> simp [hybrid,h]

theorem hybrid_step (i : Fin k) (x y : Vertex k) :
    x i * residualProd i (hybrid i.val x y) = labelProd (hybrid i.val x y) ∧
    y i * residualProd i (hybrid i.val x y) = labelProd (hybrid (i.val+1) x y) := by
  have t : residualProd i (hybrid i.val x y) = residualProd i (hybrid (i.val+1) x y) := by
    apply prod_congr rfl
    intro j hj
    have := (mem_erase.mp hj).1
    have e : j.val < i.val ↔ j.val < i.val+1 := by omega
    simp only [hybrid,e]
  constructor
  · simpa [hybrid,labelProd,residualProd] using
      (univ.mul_prod_erase (hybrid i.val x y) (mem_univ i))
  · rw [t]
    simpa [hybrid,labelProd,residualProd] using
      (univ.mul_prod_erase (hybrid (i.val+1) x y) (mem_univ i))

end GraphCounts.BitLayer.OnePass.Cut
