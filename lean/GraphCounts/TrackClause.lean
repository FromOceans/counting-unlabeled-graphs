import GraphCounts.CertificateCount

/-! Read the original and copied input predicates at coordinates 4 and 2.
The order on that same pair enforces downward closure of the two tracks. -/
namespace GraphCounts.Tableau.Tape.GridClause.Layout.Joint.Source.Certificate
open Finset Decode.Row Colored
variable {A Q : Type} {d : ℕ}

inductive Test
  | here (t : Track)
  | there (t : Track)
  | lt
  | mask (k : Bool)
  deriving Fintype

def permitted (v : Test → Bool) :=
  (∃ t, v (.here t) = true ∧ ∀ k, v (.mask k) = flag t k) ∧
  ∀ t k, v .lt = true → v (.there t) = true → flag t k = true → v (.mask k) = true

abbrev Masks (d : ℕ) := Bool → Row d {4} → Bool
abbrev PairRow (d : ℕ) := Row d (supportOf .xz)
abbrev Truth (d : ℕ) := PairRow d → {v // permitted v}

variable (L : Links (d+1) 5)

def maskEquiv : Masks d ≃ (Bool → Domain d → Bool) :=
  Equiv.piCongrRight fun _ => Equiv.arrowCongr
    (single.trans (common L {4})).symm (Equiv.refl Bool)

def point : Domain d × Domain d ≃ PairRow d :=
  (slotPair .xz).trans (common L _)

variable (c : Codec A) (n q : ℕ) (start : Q) (accept : Q → Prop) (r : Rule A Q)
variable (f : Full start accept r d) (p : Masks d)

def bits (x : PairRow d) : Test → Bool
  | .here t => src start accept r (baseRows start accept r f) (.input (c t)) fun a =>
      x ⟨a.val,mem_insert.mpr (Or.inl (mem_singleton.mp a.property))⟩
  | .there t => occ start accept r (baseRows start accept r f) (.input (c t)) fun a =>
      x ⟨a.val,mem_insert.mpr (Or.inr a.property)⟩
  | .lt => auxRows start accept r f .xz x
  | .mask k => p k fun a => x ⟨a.val,by simp [supportOf,left,right,mem_singleton.mp a.property]⟩

def interprets (s : Order d) (z : Data A Q d) :=
  links start accept r (baseRows start accept r f) = linkData L ∧
  src start accept r (baseRows start accept r f) =
    sourceTable z.1 z.2 (markers s.property) L 0 role ∧
  decodeAux L (auxRows start accept r f) = fun _ => table s.val

theorem witnesses (hf : feasible start accept r f) :
    ∃ (P : Links (d+1) 5) (s : Order d) (z : Data A Q d),
      interprets P start accept r f s z := by
  obtain ⟨P,hp,_⟩ := valid_linkData start accept r _ hf.1
  obtain ⟨s,w,e,t⟩ := (passes_iff P start accept r _ hf.1 hp _).mp
    (feasible_passes start accept r P f hf hp)
  exact ⟨P,s,w,hp,e,t⟩

variable (s : Order d) (z : Data A Q d)
variable (hf : feasible start accept r f) (h : interprets L start accept r f s z)

include h in
theorem here (x y : Domain d) (t : Track) :
    bits c start accept r f p (point L (x,y)) (.here t) = true ↔ c t = z.1 x := by
  rw [bits]
  rw [h.2.1]
  have eq : (fun a : ↥(home (Atom.input (Q := Q) (c t))) =>
      point L (x,y) ⟨a.val,mem_insert.mpr (Or.inl (mem_singleton.mp a.property))⟩) =
      common L {4} (fun _ => x) := by
    funext a
    rcases a with ⟨a,ha⟩
    obtain rfl := mem_singleton.mp ha
    rfl
  rw [eq]
  simp [sourceTable,transported,common,original,home]

include h hf in
theorem there (x y : Domain d) (t : Track) :
    bits c start accept r f p (point L (x,y)) (.there t) = true ↔ c t = z.1 y := by
  have guard := forced_occ start accept r _ L h.1 (fun i => hf.1.1 (.inl (some i)))
  rw [h.2.1] at guard
  have e := (copies_iff z.1 z.2 (markers s.property) L 0 role _).mp guard
  rw [bits]
  rw [e]
  have eq : (fun a : ↥(coords (Atom.input (Q := Q) (c t))) =>
      point L (x,y) ⟨a.val,mem_insert.mpr (Or.inr a.property)⟩) =
      common L {2} (fun _ => y) := by
    funext a
    rcases a with ⟨a,ha⟩
    obtain rfl := mem_singleton.mp ha
    rfl
  rw [eq]
  simp [transported,common,atom,coords]

include h in
theorem less (x y : Domain d) :
    bits c start accept r f p (point L (x,y)) .lt = true ↔ (x,y) ∈ s.val := by
  change decodeAux L (auxRows start accept r f) .xz x y = true ↔ _
  rw [h.2.2]
  simp [table]

theorem mask (x y : Domain d) (k : Bool) :
    bits c start accept r f p (point L (x,y)) (.mask k) = maskEquiv L p k x := by
  rw [bits]
  apply congrArg (p k)
  funext a
  rcases a with ⟨a,ha⟩
  obtain rfl := mem_singleton.mp ha
  rfl


def checksTracks :=
  (∀ k, (initialSet (p k ∘ single)).card = len n q k) ∧
  ∀ x, permitted (bits c start accept r f p x)

theorem card_mask (k : Bool) :
    (initialSet (p k ∘ single)).card = (initialSet (maskEquiv L p k)).card := by
  let e := (single (d := d)).trans ((common L {4}).symm.trans single.symm)
  refine count_filter (p k ∘ single) (maskEquiv L p k) e ?_
  intro x
  change p k (single x) = p k ((common L _) (single (e x)))
  simp [e]

include h hf in
theorem checksTracks_iff :
    checksTracks c n q start accept r f p ↔ tracks c n q s z.1 (maskEquiv L p) := by
  unfold checksTracks
  rw [(point L).surjective.forall]
  rw [Prod.forall]
  simp only [permitted,here L c start accept r f p s z h,
    there L c start accept r f p s z hf h,less L c start accept r f p s z h,
    mask L c start accept r f p,card_mask L p]
  constructor
  · rintro ⟨size,all⟩
    refine ⟨size,?_,?_⟩
    · intro k x y lt hy
      obtain ⟨t,e,a⟩ := (all y y).1
      exact (all x y).2 t k lt e ((a k).symm.trans hy)
    · intro x
      obtain ⟨t,e,a⟩ := (all x x).1
      exact ⟨t,e.symm,a⟩
  · rintro ⟨size,down,ok⟩
    refine ⟨size,fun x y => ?_⟩
    obtain ⟨t,e,a⟩ := ok x
    refine ⟨⟨t,e.symm,a⟩,?_⟩
    intro u k lt eu hu
    obtain ⟨v,ev,b⟩ := ok y
    have eq := c.injective (eu.trans ev)
    subst v
    exact down k x y lt ((b k).trans hu)



theorem valid_masks (hn : n ≤ d+1) (hq : q ≤ d+1) (hf : feasible start accept r f) :
    (∃! p, checksTracks c n q start accept r f p) ↔
    restricted c n q start accept r (baseRows start accept r f) := by
  obtain ⟨P,t,w,a⟩ := witnesses start accept r f hf
  have e (u : Masks d) := (checksTracks_iff P c n q start accept r f u t w hf a).trans
    (tracks_iff c n q hn hq t w.1 (maskEquiv P u))
  constructor
  · rintro ⟨u,hu,_⟩
    exact ⟨P,t,w,a.1,a.2.1,((e u).mp hu).2⟩
  · rintro ⟨M,s,z,hm,hs,hz⟩
    have lm := (valid_linkData start accept r _ hf.1).unique hm a.1
    subst M
    obtain ⟨zw,st⟩ := source_ext P z w _ _ (hs.symm.trans a.2.1)
    have hst := order_ext s t st
    subst s
    subst z
    refine ⟨(maskEquiv P).symm (canonical n q t),(e _).mpr
      ⟨(maskEquiv P).apply_symm_apply _,hz⟩,?_⟩
    exact fun u hu => (maskEquiv P).eq_symm_apply.mpr ((e u).mp hu).1

theorem checks_restrict (hn : n ≤ d+1) (hq : q ≤ d+1) (hf : feasible start accept r f)
    (hp : checksTracks c n q start accept r f p) :
    restricted c n q start accept r (baseRows start accept r f) := by
  obtain ⟨P,t,w,a⟩ := witnesses start accept r f hf
  have tr := (checksTracks_iff P c n q start accept r f p t w hf a).mp hp
  exact ⟨P,t,w,a.1,a.2.1,((tracks_iff c n q hn hq t w.1 _).mp tr).2⟩

end GraphCounts.Tableau.Tape.GridClause.Layout.Joint.Source.Certificate