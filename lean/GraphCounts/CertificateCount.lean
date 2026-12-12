import GraphCounts.Certificate

/-! Restrict the joint multiplicity theorem to prescribed input tracks. -/
namespace GraphCounts.Tableau.Tape.GridClause.Layout.Joint.Source.Certificate
variable {A Q : Type} {d : ℕ}
variable (c : Codec A) (n q : ℕ) (start : Q) (accept : Q → Prop) (r : Rule A Q)

abbrev GoodGrid (s : Order d) := {z : Grids start accept r s // format c n q s z.val.1}

noncomputable def goodGridEquiv (hq : q ≤ d+1) (s : Order d) :
    GoodGrid c n q start accept r s ≃ Winners c n q start accept r d := by
  refine Equiv.trans ?_ (winnerEquiv c n q start accept r hq).symm
  apply Equiv.subtypeEquiv (gridsEquiv start accept r s)
  intro z
  rfl

def restricted (g : Rows start accept r (d+1)) :=
  ∃ (L : Links (d+1) 5) (s : Order d) (z : Data A Q d),
    links start accept r g = linkData L ∧
    src start accept r g = sourceTable z.1 z.2 (markers s.property) L 0 role ∧
    format c n q s z.1

def Models (d : ℕ) := {g : Rows start accept r (d+1) //
  valid start accept r (d+1) g ∧ restricted c n q start accept r g}

noncomputable def modelEquiv (hq : q ≤ d+1) :
    Models c n q start accept r d ≃
      Links (d+1) 5 × (Order d × Winners c n q start accept r d) := by
  let X := Links (d+1) 5 × (Σ s : Order d, GoodGrid c n q start accept r s)
  have unique (x : X) := grid_complete start accept r x.2.2.val.val.1 x.2.2.val.val.2
    (markers x.2.1.property) x.1 x.2.2.val.property
  choose g hg using fun x => (unique x).exists
  let F : X → Models c n q start accept r d := fun x =>
    ⟨g x,(hg x).1,x.1,x.2.1,x.2.2.val.val,(hg x).2.1,(hg x).2.2,x.2.2.property⟩
  have bij : Function.Bijective F := by
    constructor
    · rintro ⟨L,s,z⟩ ⟨M,t,w⟩ e
      have eq : g (L,⟨s,z⟩) = g (M,⟨t,w⟩) := congrArg Subtype.val e
      obtain ⟨hv,hl,hs⟩ := hg (L,⟨s,z⟩)
      obtain ⟨_,hm,ht⟩ := hg (M,⟨t,w⟩)
      rw [← eq] at hm ht
      have lm : L = M := (valid_linkData start accept r _ hv).unique hl hm
      subst M
      obtain ⟨zw,st⟩ := source_ext L z.val.val w.val.val (markers s.property) (markers t.property)
        (hs.symm.trans ht)
      have a := order_ext s t st
      subst t
      have b : z = w := Subtype.ext (Subtype.ext zw)
      subst w
      rfl
    · rintro ⟨f,hf,L,s,z,hl,hs,ok⟩
      let x : X := (L,⟨s,⟨⟨z,grid_sound start accept r z.1 z.2 (markers s.property)
        f L hf hl hs⟩,ok⟩⟩)
      exact ⟨x,Subtype.ext ((unique x).unique (hg x) ⟨hf,hl,hs⟩)⟩
  exact (Equiv.ofBijective F bij).symm.trans (Equiv.prodCongr (Equiv.refl _)
    ((Equiv.sigmaCongrRight (goodGridEquiv c n q start accept r hq)).trans
      (Equiv.sigmaEquivProd _ _)))

theorem models_card (hq : q ≤ d+1) :
    Nat.card (Models c n q start accept r d) =
      (d+1).factorial ^ 6 * Nat.card (Winners c n q start accept r d) := by
  rw [Nat.card_congr (modelEquiv c n q start accept r hq),Nat.card_prod,Nat.card_prod,
    links_card,orderTables_card,← Nat.mul_assoc,← pow_succ]

end GraphCounts.Tableau.Tape.GridClause.Layout.Joint.Source.Certificate
