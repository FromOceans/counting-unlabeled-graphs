import GraphCounts.JointSemantics

/-! Multiplicity of joint assignments whose source rows encode an ordered
computation. This is a semantic restriction, separate from its compilation. -/
namespace GraphCounts.Tableau.Tape.GridClause.Layout.Joint
open Finset
noncomputable section
variable {A Q : Type} {d : ℕ}
abbrev Order (d : ℕ) := {s : Binary (d+1) // StrictOrderTable s}

theorem order_ext (s t : Order d) (e : markers s.property = markers t.property) : s = t := by
  let p := s.property.numbering
  let q := t.property.numbering
  have aux (i : Fin (d+1)) : q (p.symm i) = i := by
    induction i using Fin.induction with
    | zero =>
      have f : ({p.symm 0} : Finset _) = {q.symm 0} := congrArg Markers.first e
      rw [singleton_inj.mp f,q.apply_symm_apply]
    | succ i ih =>
      have f : nextPairs s.property = nextPairs t.property := congrArg Markers.succ e
      have a : (p.symm i.castSucc,p.symm i.succ) ∈ nextPairs t.property :=
        f ▸ mem_image.mpr ⟨i,mem_univ _,rfl⟩
      have b := (successor_iff t.property _ _).mp ((mem_nextPairs t.property _ _).mp a)
      change (q (p.symm i.succ)).val = (q (p.symm i.castSucc)).val + 1 at b
      rw [ih] at b
      exact Fin.ext b
  apply (orderTableEquiv _).injective
  apply Equiv.ext
  intro x
  simpa only [p.symm_apply_apply] using (aux (p x)).symm

abbrev Data (A Q : Type) (d : ℕ) :=
  (Fin (d+1) → A) × (Fin (d+1) → Fin (d+1) → Cell A Q)

theorem source_ext (L : Links (d+1) 5) (z w : Data A Q d) (b c : Markers (d+1))
    (eq : sourceTable z.1 z.2 b L 0 role = sourceTable w.1 w.2 c L 0 role) :
    z = w ∧ b = c := by
  classical
  have bit (i : Atom A Q) (x : ↥(home i) → Fin (d+1)) :
      original z.1 z.2 b i x = original w.1 w.2 c i x := by
    have F := congrFun (congrFun eq i) (renameRow L 0 role (home i) x)
    simpa only [sourceTable,transported,Equiv.symm_apply_apply] using F
  let pair := fun (x y : Fin (d+1)) (a : ↥storage) => if a.val = 4 then x else y
  constructor
  · apply Prod.ext
    · funext x
      simpa [original] using bit (.input (z.1 x)) (fun _ => x)
    · funext x y
      simpa [original,stored,pair] using bit (.current (z.2 x y)) (pair x y)
  · have f : b.first = c.first := by
      ext x
      simpa [original] using bit .firstTime (fun _ => x)
    have l : b.last = c.last := by
      ext x
      simpa [original] using bit .lastTime (fun _ => x)
    have a : b.succ = c.succ := by
      ext ⟨x,y⟩
      simpa [original,pair] using bit .nextTime (pair x y)
    cases b
    cases c
    congr

variable (start : Q) (accept : Q → Prop) (r : Rule A Q)
def Accepted (d : ℕ) :=
  accepts (fun w : Fin (d+1) → A => (⟨w,0,start⟩ : Config _ A Q))
    (step shiftRank r) (fun c => accept c.state) d

def rankConfig (p : PermN (d+1)) (c : Config (Fin (d+1)) A Q) : Config (Fin (d+1)) A Q :=
  ⟨c.tape ∘ p.symm,p c.head,c.state⟩

theorem rank_step (s : Order d) (c : Config (Fin (d+1)) A Q) :
    rankConfig s.property.numbering (step (moveOn s.property) r c) =
      step shiftRank r (rankConfig s.property.numbering c) := by
  simp [rankConfig,step,moveOn,Function.comp_def,Equiv.symm_apply_eq]

def Grids (s : Order d) :=
  {z : Data A Q d // boundaryGrid id start accept r (markers s.property)
    (markers s.property) z.1 z.2}

def gridsEquiv (s : Order d) : Grids start accept r s ≃ Accepted start accept r d := by
  let p := s.property.numbering
  refine (boundaryGridEquiv s.property id start accept s.property r _ _
    (markers_valid s.property) (markers_valid s.property)).trans ?_
  let E : (Fin (d+1) → A) ≃ (Fin (d+1) → A) :=
    ⟨fun w => w ∘ p.symm,fun w => w ∘ p,by intro w; funext x; simp,
      by intro w; funext x; simp⟩
  apply Equiv.subtypeEquiv E
  intro w
  have e (k : ℕ) : rankConfig p (run (step (moveOn s.property) r)
      (startConfig s.property id start w) k) =
      run (step shiftRank r) (⟨E w,0,start⟩ : Config _ A Q) k := by
    induction k with
    | zero => simp [run,rankConfig,startConfig,p,E]
    | succ k ih => rw [run,run,rank_step,ih]
  exact iff_of_eq (congrArg (fun c => accept c.state) (e d))

def Structured (d : ℕ) := {g : Rows start accept r (d+1) //
  valid start accept r (d+1) g ∧ ∃ (L : Links (d+1) 5) (s : Order d) (z : Data A Q d),
    links start accept r g = linkData L ∧
    src start accept r g = sourceTable z.1 z.2 (markers s.property) L 0 role}

def structuredEquiv (d : ℕ) :
    Structured start accept r d ≃ Links (d+1) 5 × (Order d × Accepted start accept r d) := by
  let X := Links (d+1) 5 × (Σ s : Order d, Grids start accept r s)
  have unique (x : X) := grid_complete start accept r x.2.2.val.1 x.2.2.val.2
    (markers x.2.1.property) x.1 x.2.2.property
  choose g hg using fun x => (unique x).exists
  let F : X → Structured start accept r d := fun x =>
    ⟨g x,(hg x).1,x.1,x.2.1,x.2.2.val,(hg x).2⟩
  have bij : Function.Bijective F := by
    constructor
    · rintro ⟨L,s,z⟩ ⟨M,t,w⟩ e
      have eq : g (L,⟨s,z⟩) = g (M,⟨t,w⟩) := congrArg Subtype.val e
      obtain ⟨hv,hl,hs⟩ := hg (L,⟨s,z⟩)
      obtain ⟨_,hm,ht⟩ := hg (M,⟨t,w⟩)
      rw [← eq] at hm ht
      have lm : L = M := (valid_linkData start accept r _ hv).unique hl hm
      subst M
      obtain ⟨zw,st⟩ := source_ext L z.val w.val (markers s.property) (markers t.property)
        (hs.symm.trans ht)
      have a := order_ext s t st
      subst t
      have b : z = w := Subtype.ext zw
      subst w
      rfl
    · rintro ⟨f,hf,L,s,z,hl,hs⟩
      let x : X := (L,⟨s,⟨z,grid_sound start accept r z.1 z.2 (markers s.property)
        f L hf hl hs⟩⟩)
      exact ⟨x,Subtype.ext ((unique x).unique (hg x) ⟨hf,hl,hs⟩)⟩
  exact (Equiv.ofBijective F bij).symm.trans (Equiv.prodCongr (Equiv.refl _)
    ((Equiv.sigmaCongrRight (gridsEquiv start accept r)).trans (Equiv.sigmaEquivProd _ _)))

theorem structured_card (d : ℕ) :
    Nat.card (Structured start accept r d) =
      (d+1).factorial ^ 6 * Nat.card (Accepted start accept r d) := by
  rw [Nat.card_congr (structuredEquiv start accept r d),Nat.card_prod,Nat.card_prod,
    links_card,orderTables_card,← Nat.mul_assoc,← pow_succ]

end
end GraphCounts.Tableau.Tape.GridClause.Layout.Joint
