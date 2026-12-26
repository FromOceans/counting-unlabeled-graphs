import GraphCounts.PrimeGridSharp

/-! A read-once tree tensor network with arbitrary leaf tables and
rational bilinear contractions. Widths can be padded to a common w. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset
abbrev Wire (w : ℕ) := Fin w → ℚ

inductive Contraction (w : ℕ) where
  | input (i : ℕ) (table : ℕ → Wire w)
  | join (left right : Contraction w) (gate : Wire w →ₗ[ℚ] Wire w →ₗ[ℚ] Wire w)

variable {w : ℕ}

def leaves : Contraction w → List ℕ
  | .input i _ => [i]
  | .join l r _ => leaves l ++ leaves r

def contract : Contraction w → (ℕ → ℕ) → Wire w
  | .input i table, x => table (x i)
  | .join l r gate, x => gate (contract l x) (contract r x)

inductive Subtree : Contraction w → Contraction w → Prop where
  | root (t) : Subtree t t
  | left {s l} (r g) : Subtree s l → Subtree s (.join l r g)
  | right {s r} (l g) : Subtree s r → Subtree s (.join l r g)

variable {s t : Contraction w}

theorem subtree_mem (h : Subtree s t) : ∀ i ∈ leaves s, i ∈ leaves t := by
  induction h with
  | root => exact fun _ h => h
  | left _ _ _ ih => exact fun i hi => List.mem_append.mpr (.inl (ih i hi))
  | right _ _ _ ih => exact fun i hi => List.mem_append.mpr (.inr (ih i hi))

theorem contract_agree (t : Contraction w) {f g : ℕ → ℕ}
    (h : ∀ i ∈ leaves t, f i = g i) : contract t f = contract t g := by
  induction t with
  | input i tab => exact congrArg tab (h i (by simp [leaves]))
  | join l r gate il ir =>
    rw [contract,contract,il (fun i hi => h i (List.mem_append.mpr (.inl hi))),
      ir (fun i hi => h i (List.mem_append.mpr (.inr hi)))]

theorem cut_context (a : Subtree s t) (u : (leaves t).Nodup) (g : ℕ → ℕ) :
    ∃ C : Wire w →ₗ[ℚ] Wire w, ∀ f x : ℕ → ℕ,
      (∀ i ∈ leaves s, x i = f i) →
      (∀ i ∈ leaves t, i ∉ leaves s → x i = g i) →
      contract t x = C (contract s f) := by
  induction a with
  | root =>
    exact ⟨LinearMap.id,fun _ _ h _ => contract_agree s h⟩
  | @left l r gate a ih =>
    obtain ⟨hl,_,d⟩ := List.nodup_append.mp u
    obtain ⟨C,c⟩ := ih hl
    refine ⟨(gate.flip (contract r g)).comp C,?_⟩
    intro f x b e
    have y : contract r x = contract r g := contract_agree _ fun i hi =>
      e i (List.mem_append.mpr (.inr hi)) (fun h => d i (subtree_mem a i h) i hi rfl)
    rw [contract,y,c f x b (fun i hi => e i (List.mem_append.mpr (.inl hi)))]
    rfl
  | @right r l gate a ih =>
    obtain ⟨_,hr,d⟩ := List.nodup_append.mp u
    obtain ⟨C,c⟩ := ih hr
    refine ⟨(gate (contract l g)).comp C,?_⟩
    intro f x b e
    have y : contract l x = contract l g := contract_agree _ fun i hi =>
      e i (List.mem_append.mpr (.inl hi)) (fun h => d i hi i (subtree_mem a i h) rfl)
    rw [contract,y,c f x b (fun i hi => e i (List.mem_append.mpr (.inr hi)))]
    rfl

end GraphCounts.BitLayer.OnePass.Cut
