import GraphCounts.PrimeRoundSplit

/-! Two different mass bounds for the same divisor expansion. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section

open Extremal
variable {S g p c u : ℕ} {x f : ℕ → ℕ} {t l r : SplitTree}

def divisorInput (f : ℕ → ℕ) (d i : ℕ) := mark d (f i)
def rawVector (S : ℕ) (x f : ℕ → ℕ) (t : SplitTree) : Point S :=
  fun i => rawCount x (divisorInput f (i.val+1)) t
def lowVector (S : ℕ) (x : ℕ → ℕ) (u Q a : ℕ) (f : ℕ → ℕ) (t : SplitTree) : Point S :=
  fun i => approxCount x u Q a (divisorInput f (i.val+1)) t

theorem raw_profile (S : ℕ) (x f : ℕ → ℕ) (t : SplitTree) :
    rawVector S x f t = profileList S ((expandAt x t).map f) := by
  funext i
  simp [rawVector,rawCount,profileList,mult,List.map_map,Function.comp_def]
  rfl

theorem fits_map (h : ∀ i ∈ labels t, Fits S p c f i) (x : ℕ → ℕ) :
    ∀ j ∈ (expandAt x t).map f, 0 < j ∧ j ≤ S := by
  intro j hj
  obtain ⟨i,v,rfl⟩ := List.mem_map.mp hj
  have q := h i (expand_support x t i v)
  exact ⟨q.1,q.2.1⟩

theorem raw_charge (h : ∀ i ∈ labels t, Fits S p c f i) (x : ℕ → ℕ) (v : 0 < u) :
    c * phiCharge (rawVector S x f t) ≤ nodeMass x u t := by
  rw [raw_profile,charge_exact (fits_map h x)]
  apply le_trans _ (node_bounds x v t).1
  rw [← List.sum_map_mul_left]
  have a (L : List ℕ) (y : ∀ i ∈ L, Fits S p c f i) :
      (L.map (fun i => c*f i)).sum ≤ L.sum := by
    induction L with
    | nil => simp
    | cons i L ih =>
      obtain ⟨b,z⟩ := List.forall_mem_cons.mp y
      exact Nat.add_le_add b.2.2.2 (ih z)
  exact a _ (fun i hi => h _ (expand_support x t i hi))

theorem raw_smooth (h : ∀ i ∈ labels t, Fits S p c f i) (x : ℕ → ℕ)
    (j : Fin S) (v : 0 < rawVector S x f t j) : (word (j.val+1)).headD 0 < p := by
  by_contra! b
  have e (i) (hi : i ∈ expandAt x t) : divisorInput f (j.val+1) i = 0 := by
    have q := h _ (expand_support x t i hi)
    have y : ¬ j.val+1 ∣ f i := fun y =>
      (not_lt_of_ge b) ((leading_mono q.1 (Nat.succ_pos _) y).trans_lt q.2.2.1)
    simp [divisorInput,mark,y]
  have y : (expandAt x t).map (divisorInput f (j.val+1)) =
      (expandAt x t).map (fun _ => 0) := List.map_congr_left e
  simp [rawVector,rawCount,y] at v

def bilinearCost (g : ℕ) (A B : Point S) :=
  g * ∑ i, (i.val+1).totient * (A i * B i)

theorem raw_cross (x : ℕ → ℕ) (a : ∀ i ∈ labels l, HighAt S g p i)
    (b : ∀ i ∈ labels r, LowAt S g p i) :
    G (expandAt x l) (expandAt x r) =
      bilinearCost g (rawVector S x (highPart g p) l) (rawVector S x (lowPart g) r) := by
  have y := fits_map (t := r) (fun i hi => low_fit (b i hi)) x
  rw [split_join (fun i hi => a i (expand_support x l i hi))
    (fun j hj => b j (expand_support x r j hj)),← gram_list _ _ y,sum_range_succ',
    Nat.totient_zero,zero_mul,add_zero,sum_range,bilinearCost,raw_profile,raw_profile]
  apply congrArg (g*·)
  apply sum_congr rfl
  intro i _
  unfold profileList
  rw [mul_comm (mult _ ((expandAt x r).map (lowPart g)))]

end
end GraphCounts.BitLayer.OnePass.Cut
