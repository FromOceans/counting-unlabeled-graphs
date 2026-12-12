import GraphCounts.TrackClause

/-! Add the two masks and a uniquely forced truth label to the source layout. -/
namespace GraphCounts.Tableau.Tape.GridClause.Layout.Joint.Source.Certificate
open Finset Decode.Row Colored
variable {A Q : Type} {d : ℕ}
abbrev Name (A Q : Type) := Idx A Q ⊕ Option Bool

def schema : Name A Q → Finset ℕ
  | .inl i => scope i
  | .inr none => supportOf .xz
  | .inr (some _) => {4}

theorem bounded (i : Name A Q) : schema i ⊆ range 6 := by
  rcases i with i | (_ | k)
  · exact Source.bound i
  · change supportOf .xz ⊆ range 6
    decide
  · change ({4} : Finset ℕ) ⊆ range 6
    decide

variable (c : Codec A) (n q : ℕ) (start : Q) (accept : Q → Prop) (r : Rule A Q)

def colors : Name A Q → Type
  | .inl i => paint start accept r i
  | .inr none => {v // permitted v}
  | .inr (some _) => Bool

noncomputable instance [Fintype A] [Fintype Q] (i : Name A Q) :
    Fintype (colors start accept r i) := by
  classical
  rcases i with i | (_ | k) <;> unfold colors <;> infer_instance

def name : Test → Name A Q
  | .here t => .inl (.inl (.inl (.src (.input (c t)))))
  | .there t => .inl (.inl (.inl (.occurrence (.input (c t)))))
  | .lt => .inl (.inr (some .xz))
  | .mask k => .inr (some k)

def clause : Spec (colors start accept r) schema Test where
  whole := .inr none
  part := name c
  sub i := by
    cases i <;> simp only [name,schema,scope,fields,Layout.schema,home,coords] <;> decide
  allow := permitted
  label := Equiv.refl _
  bit i := by cases i <;> exact Equiv.refl _

abbrev Assignment (d : ℕ) := (j : Name A Q) → Row d (schema j) → colors start accept r j

def assemble (f : Full start accept r d) (p : Masks d) (t : Truth d) :
    Assignment start accept r d
  | .inl j => f j
  | .inr (some k) => p k
  | .inr none => t

variable (g : Assignment start accept r d)

def old : Full start accept r d := fun j => g (.inl j)
def masks : Masks d := fun k => g (.inr (some k))
def truth : Truth d := g (.inr none)

theorem assemble_old :
    assemble start accept r (old start accept r g) (masks start accept r g)
      (truth start accept r g) = g := by
  funext i
  rcases i with j | (_ | k) <;> rfl

theorem truth_iff : (clause c start accept r).holds g ↔
    ∀ x, (truth start accept r g x).val =
      bits c start accept r (old start accept r g) (masks start accept r g) x := by
  constructor
  · intro h x
    funext i
    cases i <;> exact h x _
  · intro h x i
    cases i <;> exact congrFun (h x) _

noncomputable def maskSize (k : Bool) := (selected g (.inr (some k)) true).card

theorem maskSize_eq (k : Bool) :
    maskSize start accept r g k = (initialSet (masks start accept r g k ∘ single)).card := by
  unfold maskSize selected
  symm
  convert count_filter (masks start accept r g k ∘ single) (masks start accept r g k)
    single (fun _ => rfl) using 1
  apply congrArg Finset.card
  ext
  simp [masks]

def validAssignment := feasible start accept r (old start accept r g) ∧
  (∀ k, maskSize start accept r g k = len n q k) ∧ (clause c start accept r).holds g

theorem valid_checks (hg : validAssignment c n q start accept r g) :
    checksTracks c n q start accept r (old start accept r g) (masks start accept r g) := by
  refine ⟨fun k => (maskSize_eq start accept r g k).symm.trans (hg.2.1 k),?_⟩
  intro x
  rw [← (truth_iff c start accept r g).mp hg.2.2 x]
  exact (truth start accept r g x).property

theorem extend (f : Full start accept r d) (p : Masks d) (hf : feasible start accept r f)
    (hp : checksTracks c n q start accept r f p) :
    ∃ g : Assignment start accept r d, validAssignment c n q start accept r g ∧
      old start accept r g = f := by
  let t : Truth d := fun x => ⟨_,hp.2 x⟩
  let y := assemble start accept r f p t
  exact ⟨y,⟨hf,fun k => (maskSize_eq start accept r y k).trans (hp.1 k),
    (truth_iff c start accept r y).mpr fun _ => rfl⟩,rfl⟩

noncomputable def assignmentEquiv (hn : n ≤ d+1) (hq : q ≤ d+1) :
    {g : Assignment start accept r d // validAssignment c n q start accept r g} ≃
      Models c n q start accept r d := by
  let F : {g : Assignment start accept r d // validAssignment c n q start accept r g} →
      Models c n q start accept r d := fun x =>
    ⟨baseRows start accept r (old start accept r x.val),x.property.1.1,
      checks_restrict c n q start accept r _ _ hn hq x.property.1
        (valid_checks c n q start accept r _ x.property)⟩
  apply Equiv.ofBijective F
  constructor
  · rintro ⟨x,hx⟩ ⟨y,hy⟩ e
    have a : old start accept r x = old start accept r y := congrArg Subtype.val
      ((feasibleEquiv start accept r d).injective
        (show feasibleEquiv start accept r d ⟨_,hx.1⟩ = feasibleEquiv start accept r d ⟨_,hy.1⟩
          from Subtype.ext (congrArg (fun w : Models c n q start accept r d => w.val) e)))
    have px := valid_checks c n q start accept r x hx
    have py := valid_checks c n q start accept r y hy
    rw [← a] at py
    have b := ((valid_masks c n q start accept r _ hn hq hx.1).mpr
      (checks_restrict c n q start accept r _ _ hn hq hx.1 px)).unique px py
    have t : truth start accept r x = truth start accept r y := by
      funext z
      apply Subtype.ext
      rw [(truth_iff c start accept r x).mp hx.2.2,(truth_iff c start accept r y).mp hy.2.2,a,b]
    exact Subtype.ext ((assemble_old start accept r x).symm.trans (by rw [a,b,t,assemble_old]))
  · rintro ⟨b,hb,ok⟩
    have ex : ∃ f : Full start accept r d, feasible start accept r f ∧
        baseRows start accept r f = b := by
      obtain ⟨L,s,z,hl,hs,_⟩ := ok
      obtain ⟨u,e⟩ := (feasibleEquiv start accept r d).surjective ⟨b,hb,L,s,z,hl,hs⟩
      exact ⟨u.val,u.property,congrArg Subtype.val e⟩
    obtain ⟨f,hf,rfl⟩ := ex
    obtain ⟨p,hp,_⟩ := (valid_masks c n q start accept r f hn hq hf).mpr ok
    obtain ⟨x,hx,eq⟩ := extend c n q start accept r f p hf hp
    exact ⟨⟨x,hx⟩,Subtype.ext (congrArg (baseRows start accept r) eq)⟩

theorem assignment_card (hn : n ≤ d+1) (hq : q ≤ d+1) :
    Nat.card {g : Assignment start accept r d // validAssignment c n q start accept r g} =
    (d+1).factorial ^ 6 * Nat.card (Winners c n q start accept r d) :=
  (Nat.card_congr (assignmentEquiv c n q start accept r hn hq)).trans
    (models_card c n q start accept r hq)

end GraphCounts.Tableau.Tape.GridClause.Layout.Joint.Source.Certificate
