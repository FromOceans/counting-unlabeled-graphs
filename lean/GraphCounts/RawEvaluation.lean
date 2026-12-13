import GraphCounts.FilterBounds

/-! Replace dependent enumeration of successful tests by a rectangular scan.
No choice of an enumeration for the accepting subset is needed. -/
namespace GraphCounts.Decode.Row
open Finset

theorem scan_subtype {X : Type} [Fintype X] (p : X → Prop) [DecidablePred p]
    [Fintype {x // p x}] (f : {x // p x} → ℕ) :
    (∑ x : X, if e : p x then f ⟨x,e⟩ else 0) = ∑ x, f x := by
  let g (x : X) := if e : p x then f ⟨x,e⟩ else 0
  calc
    _ = ∑ x ∈ univ.filter p, g x := by
      change (∑ x : X, g x) = _
      symm
      apply sum_subset (filter_subset _ _)
      intro x hx h
      have he : ¬ p x := fun e => h (mem_filter.mpr ⟨hx,e⟩)
      exact dif_neg he
    _ = ∑ x : {x // p x}, g x.val := sum_subtype _ (by simp) g
    _ = _ := by
      apply sum_congr rfl
      intro x _
      exact dif_pos x.property

variable {k : ℕ} (r : ℕ) (test : (Fin k → ℕ) → Target k → Bool)

def scanEntry (F : (Fin k → ℕ) → Target k → ℕ) (x : RawBox k r) :=
  if e : ∀ i j, x.2.2.2 i j = x.2.2.2 j i then
    let b : Box k r := ⟨x,e⟩
    if test (sizes b) (target b) then F (sizes b) (target b) else 0
  else 0

theorem scan_eq (F : (Fin k → ℕ) → Target k → ℕ) :
    (∑ x, scanEntry r test F x) =
      ∑ b : Accepted test r, F (sizes b.val) (target b.val) := by
  let g (b : Box k r) := if test (sizes b) (target b) then F (sizes b) (target b) else 0
  calc
    _ = ∑ b, g b := scan_subtype (fun x : RawBox k r => ∀ i j, x.2.2.2 i j = x.2.2.2 j i) g
    _ = _ := by
      rw [← scan_subtype (fun b : Box k r => test (sizes b) (target b) = true)
        (fun b => F (sizes b.val) (target b.val))]
      apply sum_congr rfl
      intro b _
      simp [g]

end GraphCounts.Decode.Row

namespace GraphCounts.UnaryVerifier
open Finset Decode Decode.Row
open Tableau.Tape.GridClause.Layout.Joint.Source.Certificate
variable {A Q : Type} [Fintype A] [Fintype Q] (V : UnaryVerifier A Q)

noncomputable def entry (n : ℕ) (v : Fin (V.queries n) → ℕ) :=
  scanEntry (V.groupCap n) (pass V.codec n (V.length n) V.start V.accept V.rule (V.steps n))
    (fun s u => directFamilies (lookup v) s u (V.factor n))

theorem scan_sum (n : ℕ) (v : Fin (V.queries n) → ℕ) :
    (∑ x, V.entry n v x) = ∑ b : V.Targets n,
      directFamilies (lookup v) (sizes b.val) (target b.val) (V.factor n) :=
  scan_eq _ _ _

noncomputable def scan (n : ℕ) (v : Fin (V.queries n) → ℕ) :=
  (∑ x, V.entry n v x) / (V.steps n+1).factorial^6

theorem scan_correct (n : ℕ) (v : Fin (V.queries n) → ℕ) (hv : ∀ i, v i = a i.val) :
    V.scan n v = V.witnesses n := by
  rw [scan,V.scan_sum]
  exact V.direct_correct n v hv

theorem scan_bits (n : ℕ) (v : Fin (V.queries n) → ℕ) (hv : ∀ i, v i = a i.val)
    (S : Finset (RawBox V.groups (V.groupCap n))) :
    (∑ x ∈ S, V.entry n v x).size ≤ V.finalBits n := by
  have h : (∑ x ∈ S, V.entry n v x) ≤ ∑ x, V.entry n v x :=
    sum_le_sum_of_subset (subset_univ _)
  rw [V.scan_sum] at h
  have eq : (∑ b : V.Targets n, directFamilies (lookup v) (sizes b.val)
      (target b.val) (V.factor n)) = V.subtotal n univ := by
    apply sum_congr rfl
    intro b _
    rw [directFamilies_eq]
    apply congrArg ((target b.val).recoverFamilies (sizes b.val) (V.factor n))
    funext i
    have lt : i.val < V.queries n := mem_range.mp
      (query_subset V.codec n (V.length n) V.start V.accept V.rule (V.steps n)
        (mem_biUnion.mpr ⟨b,mem_univ _,i.property⟩))
    rw [lookup,dif_pos lt,hv]
  rw [eq] at h
  exact Nat.size_le.mpr (lt_of_le_of_lt h (Nat.size_le.mp (V.subtotal_bits n univ)))

end GraphCounts.UnaryVerifier
