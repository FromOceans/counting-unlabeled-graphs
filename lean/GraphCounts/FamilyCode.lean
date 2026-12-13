import GraphCounts.MergeCode

/-! Explicit accepted-target enumeration and compilation of each family. -/
namespace GraphCounts.Enumeration
open Decode Decode.Row

def restrict {α : Type} (a : Enumeration α) (p : α → Prop) [DecidablePred p] :
    Enumeration {x // p x} where
  data := (a.data.filter (fun x => decide (p x))).attach.map
    (fun x => ⟨x.val,by have h := List.mem_filter.mp x.property; exact of_decide_eq_true h.2⟩)
  unique := by
    apply List.Nodup.map _ (a.unique.filter _).attach
    intro x y h
    exact Subtype.ext (congrArg (fun z : {x // p x} => z.val) h)
  complete := by
    intro x
    exact List.mem_map.mpr ⟨⟨x.val,List.mem_filter.mpr
      ⟨a.complete _,decide_eq_true x.property⟩⟩,List.mem_attach _ _,rfl⟩

def symmetric (k r : ℕ) : Enumeration (Box k r) :=
  (boxes k r).restrict fun b => ∀ i j, b.2.2.2 i j = b.2.2.2 j i

def accepted {k : ℕ} (test : (Fin k → ℕ) → Target k → Bool) (r : ℕ) :
    Enumeration (Accepted test r) :=
  (symmetric k r).restrict fun b => test (sizes b) (target b) = true

end GraphCounts.Enumeration

namespace GraphCounts.Register.Code
open Arithmetic Mark.Joint Decode Decode.Row
variable {k : ℕ} (n : Fin k → ℕ) (u : Target k) (Z : ℕ)

def normalizeCode : Code Unit Unit :=
  let a := normalization (tagsFor n) n u.cycles (indices k)
  let b := ((indices k).map (fun j => (n j).factorial)).prod
  let t := binary .div (binary .mul (get ()) (lit a)) (lit (planSize n).factorial)
  binary .div (binary .mul t (lit Z)) (lit b)

theorem normalize_model (v : Unit → ℕ) :
    (normalizeCode n u Z).Models v
      (normalizeRun n u.cycles (fun j => groupScale (tagsFor n) j) (planSize n) (v ()) Z) := by
  unfold normalizeCode normalizeRun
  apply Models.bin
  · apply Models.bin
    · apply Models.bin
      · apply Models.bin
        · exact model_input _ _
        · constructor
          · rw [lit_out,fixed_val]; rfl
          · exact Nat.zero_le _
      · exact ⟨rfl,Nat.zero_le _⟩
    · exact ⟨rfl,le_rfl⟩
  · constructor
    · rw [lit_out,fixed_val]; rfl
    · exact Nat.zero_le _

def familyCode := (mergeCode n u).seq (normalizeCode n u Z)

def familyCap (x : ℕ) := mergeCap x+x

theorem family_poly : NatPolynomial familyCap := merge_poly.add .var

theorem family_spec (o : ℕ → ℕ) (h : Accurate o n) :
    (familyCode n u Z).Within o (familyRun o n u Z) familyCap :=
  within_seq (b := fun y => normalizeRun n u.cycles (fun j => groupScale (tagsFor n) j)
    (planSize n) y Z) merge_poly (merge_spec o n u h) (normalize_model n u Z)

def targetsCode (test : (Fin k → ℕ) → Target k → Bool) (r : ℕ) (z : ℕ) :=
  foldCode (fun b : Accepted test r => familyCode (sizes b.val) (target b.val) z)
    (Enumeration.accepted test r).data

def finishCode (m : ℕ) : Code Unit Unit :=
  binary .div (get ()) (lit (m.factorial^6))

theorem finish_model (m : ℕ) (v : Unit → ℕ) :
    (finishCode m).Models v (finish m (v ())) := by
  unfold finishCode finish
  apply Models.bin
  · exact model_input _ _
  · exact ⟨rfl,Nat.zero_le _⟩

end GraphCounts.Register.Code
