import GraphCounts.PrimeRoundMessage
import GraphCounts.PrimeNearTree

/-! Realize any deterministic pair transition on finitely many
messages by a bilinear map on rational wires. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


variable {w : ℕ}

theorem alphabet_code {α : Type} [Inhabited α] (A : Finset α) (v : 0 < w)
    (h : A.card ≤ w) : ∃ enc : α → Fin w, ∃ dec : Fin w → α,
      ∀ x ∈ A, dec (enc x) = x := by
  let e := Fintype.equivFinOfCardEq (Fintype.card_coe A)
  let k : ↥A → Fin w := fun x => Fin.castLE h (e x)
  have i : Function.Injective k := (Fin.castLE_injective h).comp e.injective
  refine ⟨fun x => if b : x ∈ A then k ⟨x,b⟩ else ⟨0,v⟩,
    Function.extend k Subtype.val (fun _ => default),?_⟩
  intro x b
  simp only [dif_pos b,i.extend_apply]

def signal (i : Fin w) (a : ℚ) : Wire w := fun j => if j = i then a else 0

def route (F : Fin w → Fin w → Wire w) : Wire w →ₗ[ℚ] Wire w →ₗ[ℚ] Wire w :=
  LinearMap.mk₂ ℚ (fun x y => ∑ i, ∑ j, (x i * y j) • F i j)
    (by intros; simp only [Pi.add_apply,add_mul,add_smul,sum_add_distrib])
    (by intros; simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,mul_smul,Finset.smul_sum])
    (by intros; simp only [Pi.add_apply,mul_add,add_smul,sum_add_distrib])
    (by
      intro c x y
      simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm _ c,mul_smul,Finset.smul_sum])

theorem route_signal (F : Fin w → Fin w → Wire w) (i j : Fin w) (a b : ℚ) :
    route F (signal i a) (signal j b) = (a*b) • F i j := by
  change (∑ k, ∑ l, (signal i a k * signal j b l) • F k l) = _
  rw [sum_eq_single i]
  · rw [sum_eq_single j]
    · simp [signal]
    · intro k _ h; simp [signal,h]
    · simp
  · intro k _ h; simp [signal,h]
  · simp

theorem scale_signal (a b : ℚ) (i : Fin w) : a • signal i b = signal i (a*b) := by
  funext j
  by_cases h : j = i <;> simp [signal,h]

def readWire (w : ℕ) (c : ℚ) : Wire w →ₗ[ℚ] ℚ where
  toFun x := c * ∑ i, x i
  map_add' := by intros; simp [sum_add_distrib,mul_add]
  map_smul' := by intros; simp [← mul_sum,mul_left_comm]

theorem read_signal (i : Fin w) (a c : ℚ) : readWire w c (signal i a) = c*a := by
  change c * ∑ j, signal i a j = _
  simp [signal]

end
end GraphCounts.BitLayer.OnePass.Cut
