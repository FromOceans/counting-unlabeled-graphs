import GraphCounts.SourceRead

/-! Extend the joint layout by five binary order tables and one forced
truth label on the full six-coordinate row. -/
namespace GraphCounts.Tableau.Tape.GridClause.Layout.Joint.Source
open Finset Decode.Row Colored
variable {A Q : Type} {d : ℕ}

abbrev Idx (A Q : Type) := Key A Q ⊕ Option Slot
def scope : Idx A Q → Finset ℕ
  | .inl i => fields i
  | .inr none => range 6
  | .inr (some i) => supportOf i

theorem bound (j : Idx A Q) : scope j ⊆ range 6 := by
  rcases j with i | (_ | i)
  · exact limited i
  · exact Subset.rfl
  · change supportOf i ⊆ range 6
    cases i <;> decide

def part : Bit A Q → Idx A Q
  | .src i => .inl (.inl (.src i))
  | .eq i j => .inl (.inl (.link i j))
  | .lt i => .inr (some i)
  | .next => .inl (.inl (.occurrence .nextTime))

variable (start : Q) (accept : Q → Prop) (r : Rule A Q)

def paint : Idx A Q → Type
  | .inl i => colors start accept r i
  | .inr none => {v : Bit A Q → Bool // allow v}
  | .inr (some _) => Bool

noncomputable instance [Fintype A] [Fintype Q] (i : Idx A Q) :
    Fintype (paint start accept r i) := by
  classical
  rcases i with i | (_ | i) <;> unfold paint <;> infer_instance

def checkSource : Spec (paint start accept r) scope (Bit A Q) where
  whole := .inr none
  part := part
  sub i := bound (part i)
  allow := allow
  label := Equiv.refl _
  bit i := by cases i <;> exact Equiv.refl _

abbrev Full (d : ℕ) := (j : Idx A Q) → Row d (scope j) → paint start accept r j
abbrev Labels (A Q : Type) (d : ℕ) := Row d (range 6) → {v : Bit A Q → Bool // allow v}
variable (g : Rows start accept r (d+1)) (a : Aux d)

def pack (t : Labels A Q d) : Full start accept r d
  | .inl j => g j
  | .inr (some i) => a i
  | .inr none => t

def values (x : Row d (range 6)) : Bit A Q → Bool
  | .src i => src start accept r g i fun j => x ⟨j.val,bound (part (.src i)) j.property⟩
  | .eq i j => links start accept r g i j fun k =>
      x ⟨k.val,limited (A := A) (Q := Q) (.inl (.link i j)) k.property⟩
  | .lt i => a i fun j => x ⟨j.val,bound (A := A) (Q := Q) (.inr (some i)) j.property⟩
  | .next => occ start accept r g .nextTime fun j =>
      x ⟨j.val,limited (A := A) (Q := Q) (.inl (.occurrence .nextTime)) j.property⟩

theorem label_iff (t : Labels A Q d) :
    (checkSource start accept r).holds (pack start accept r g a t) ↔
      ∀ x, (t x).val = values start accept r g a x := by
  constructor
  · intro h x
    funext i
    cases i <;> exact h x _
  · intro h x i
    cases i <;> exact congrFun (h x) _

variable (L : Links (d+1) 5)

def physical (p : Fin 6 → Domain d) : Row d (range 6) :=
  common L _ (fun j => p ⟨j.val,mem_range.mp j.property⟩)

theorem physical_surj : Function.Surjective (physical (d := d) L) := by
  intro z
  obtain ⟨x,rfl⟩ := (common L _).surjective z
  exact ⟨fun i => x ⟨i.val,mem_range.mpr i.isLt⟩,rfl⟩

theorem values_src (p : Fin 6 → Domain d) (i : Atom A Q) :
    values start accept r g a (physical L p) (.src i) =
      read L start accept r g (p 4) (p 5) i := by
  apply congrArg (src start accept r g i)
  funext j
  rcases j with ⟨j,h⟩
  have hj : j = 4 ∨ j = 5 := by
    cases i <;> simp [home,storage] at h <;> simp [h]
  rcases hj with rfl | rfl <;> rfl

theorem values_eq (hl : links start accept r g = linkData L)
    (p : Fin 6 → Domain d) (i j : Fin 6) :
    values start accept r g a (physical L p) (.eq i j) = decide (p i = p j) := by
  unfold values
  rw [hl]
  change decide ((L.val 0 (role i.val) (p i), L.val 0 (role j.val) (p j)) ∈
      graphOf (L.val i j)) = _
  simp [graph_mem,role_val,link_comp]

theorem values_lt (p : Fin 6 → Domain d) (i : Slot) :
    values start accept r g a (physical L p) (.lt i) =
      decodeAux L a i (p (left i)) (p (right i)) := by
  apply congrArg (a i)
  funext j
  rcases j with ⟨j,h⟩
  simp only [supportOf,mem_insert,mem_singleton] at h
  rcases h with rfl | rfl <;> cases i <;> rfl

theorem values_next (p : Fin 6 → Domain d) :
    values start accept r g a (physical L p) .next =
      readNext L start accept r g (p 0) (p 1) := by
  apply congrArg (occ start accept r g .nextTime)
  funext j
  rcases j with ⟨j,h⟩
  simp only [coords,mem_insert,mem_singleton] at h
  rcases h with rfl | rfl <;> rfl


theorem tests_iff (hl : links start accept r g = linkData L) :
    (∀ x, allow (values start accept r g a x)) ↔
      localTests (read L start accept r g) (decodeAux L a) (readNext L start accept r g) := by
  rw [(physical_surj L).forall]
  simp only [allow,values_src,values_lt,values_eq start accept r g a L hl,values_next]
  constructor
  · intro h x y z u v
    exact h ![u,v,z,x,x,y]
  · intro h p
    have e := h (p 4) (p 5) (p 2) (p 0) (p 1)
    have l (i) : ![p 0,p 1,p 2,p 4,p 4,p 5] (left i) = p (left i) := by cases i <;> rfl
    have t (i) : ![p 0,p 1,p 2,p 4,p 4,p 5] (right i) = p (right i) := by cases i <;> rfl
    simp only [rules,l,t] at e
    exact e

theorem unique_labels (hl : links start accept r g = linkData L) :
    (∃! t, (checkSource start accept r).holds (pack start accept r g a t)) ↔
      localTests (read L start accept r g) (decodeAux L a) (readNext L start accept r g) := by
  rw [← tests_iff start accept r g a L hl]
  constructor
  · rintro ⟨t,ht,_⟩ x
    rw [← (label_iff start accept r g a t).mp ht x]
    exact (t x).property
  · intro h
    refine ⟨fun x => ⟨_,h x⟩,(label_iff start accept r g a _).mpr (fun _ => rfl),?_⟩
    intro t ht
    funext x
    exact Subtype.ext ((label_iff start accept r g a t).mp ht x)



variable (f : Full start accept r d)
def baseRows : Rows start accept r (d+1) := fun j => f (.inl j)
def auxRows : Aux d := fun i => f (.inr (some i))
def labels : Labels A Q d := f (.inr none)

theorem unpack : pack start accept r (baseRows start accept r f) (auxRows start accept r f)
    (labels start accept r f) = f := by
  funext i
  rcases i with j | (_ | i) <;> rfl

def feasible :=
  let b := baseRows start accept r f
  valid start accept r (d+1) b ∧
  (number start accept r b .firstTime = 1 ∧ number start accept r b .lastTime = 1 ∧
    number start accept r b .nextTime = d) ∧ (checkSource start accept r).holds f

theorem feasible_passes (hf : feasible start accept r f)
    (hl : links start accept r (baseRows start accept r f) = linkData L) :
    passes L start accept r (baseRows start accept r f) (auxRows start accept r f) := by
  refine ⟨(size_iff L start accept r _).mpr hf.2.1,
    (tests_iff start accept r _ _ L hl).mp ?_⟩
  have hc := hf.2.2
  rw [← unpack start accept r f] at hc
  intro x
  rw [← (label_iff start accept r _ _ _).mp hc x]
  exact (labels start accept r f x).property

noncomputable def feasibleEquiv (d : ℕ) :
    {f : Full start accept r d // feasible start accept r f} ≃ Structured start accept r d := by
  let F : {f : Full start accept r d // feasible start accept r f} →
      Structured start accept r d := fun f => by
    let b := baseRows start accept r f.val
    have hv : valid start accept r (d+1) b := f.property.1
    refine ⟨b,hv,?_⟩
    obtain ⟨P,hp,_⟩ := valid_linkData start accept r b hv
    obtain ⟨s,w,he,_⟩ := (passes_iff P start accept r b hv hp _).mp
      (feasible_passes start accept r P f.val f.property hp)
    exact ⟨P,s,w,hp,he⟩
  apply Equiv.ofBijective F
  constructor
  · rintro ⟨x,hx⟩ ⟨y,hy⟩ eq
    have e : baseRows start accept r x = baseRows start accept r y := congrArg Subtype.val eq
    obtain ⟨P,hp,_⟩ := valid_linkData start accept r _ hx.1
    have hq := hp
    rw [e] at hq
    have px := feasible_passes start accept r P x hx hp
    have py := feasible_passes start accept r P y hy hq
    rw [← e] at py
    have ea := passes_unique P start accept r _ hx.1 hp _ _ px py
    have cx := hx.2.2
    have cy := hy.2.2
    rw [← unpack start accept r x] at cx
    rw [← unpack start accept r y,← e,← ea] at cy
    have et := ((unique_labels start accept r _ _ P hp).mpr px.2).unique cx cy
    apply Subtype.ext
    exact (unpack start accept r x).symm.trans (by rw [e,ea,et,unpack])
  · rintro ⟨b,hb,P,s,w,hp,he⟩
    let u := (decodeAux P).symm (fun _ => table s.val)
    have pass := (passes_iff P start accept r b hb hp u).mpr
      ⟨s,w,he,(decodeAux P).apply_symm_apply _⟩
    obtain ⟨t,ht,_⟩ := (unique_labels start accept r b u P hp).mpr pass.2
    exact ⟨⟨pack start accept r b u t,hb,(size_iff P start accept r b).mp pass.1,ht⟩,rfl⟩

theorem feasible_card (d : ℕ) :
    Nat.card {f : Full start accept r d // feasible start accept r f} =
      (d+1).factorial ^ 6 * Nat.card (Accepted start accept r d) :=
  (Nat.card_congr (feasibleEquiv start accept r d)).trans (structured_card start accept r d)

end GraphCounts.Tableau.Tape.GridClause.Layout.Joint.Source