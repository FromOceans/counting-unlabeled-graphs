import GraphCounts.TapeOracle

/-! Prescribed unary and binary tracks. The tape alphabet can contain work
symbols outside the image of the input encoding. -/
namespace GraphCounts.Tableau.Tape.GridClause.Layout.Joint.Source.Certificate
open Finset
variable {A Q : Type} {d n q : ℕ}
abbrev Track := Bool × Option Bool
abbrev Codec (A : Type) := Track ↪ A

def put (n : ℕ) (w : Fin q → Bool) (i : ℕ) : Track :=
  (decide (i < n),if h : i < q then some (w ⟨i,h⟩) else none)

def flag (t : Track) : Bool → Bool
  | false => t.1
  | true => t.2.isSome

def len (n q : ℕ) : Bool → ℕ
  | false => n
  | true => q

theorem flag_put (w : Fin q → Bool) (i : ℕ) (k : Bool) :
    flag (put n w i) k = decide (i < len n q k) := by
  cases k <;> by_cases h : i < q <;> simp [put,flag,len,h]

variable (c : Codec A) (n : ℕ)

def tape (d : ℕ) (w : Fin q → Bool) (i : Domain d) : A := c (put n w i.val)

theorem tape_injective (hq : q ≤ d+1) : Function.Injective (tape c n d (q := q)) := by
  intro w v e
  funext i
  have t := congrArg Prod.snd (c.injective (congrFun e ⟨i.val,i.isLt.trans_le hq⟩))
  simpa [put,i.isLt] using t

def initialSet (p : Domain d → Bool) : Finset (Domain d) := univ.filter fun x => p x = true

theorem initialSet_iff (hn : n ≤ d+1) (s : Order d) (p : Domain d → Bool) :
    ((initialSet p).card = n ∧ ∀ x y, (x,y) ∈ s.val → p y = true → p x = true) ↔
    ∀ x, p x = decide ((s.property.numbering x).val < n) := by
  let cut := (univ : Finset (Domain d)).filter fun x => (s.property.numbering x).val < n
  have size : cut.card = n := by
    rw [← Fintype.card_fin n,← card_univ]
    apply card_bij (fun x h => (⟨(s.property.numbering x).val,(mem_filter.mp h).2⟩ : Fin n))
    · intros; exact mem_univ _
    · intro x hx y hy e
      exact s.property.numbering.injective (Fin.ext (congrArg (fun a : Fin n => a.val) e))
    · intro y _
      let i : Domain d := ⟨y.val,y.isLt.trans_le hn⟩
      refine ⟨s.property.numbering.symm i,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
      · rw [Equiv.apply_symm_apply]; exact y.isLt
      · apply Fin.ext
        simp [i]
  constructor
  · rintro ⟨sz,down⟩ x
    have sub : initialSet p ⊆ cut := by
      intro y hy
      by_contra bad
      have large : n ≤ (s.property.numbering y).val := by simpa [cut] using bad
      have le : cut ⊆ initialSet p := by
        intro z hz
        have lt : s.property.rank z < s.property.rank y :=
          (show (s.property.numbering z).val < (s.property.numbering y).val from
            lt_of_lt_of_le (mem_filter.mp hz).2 large)
        exact mem_filter.mpr ⟨mem_univ _,down _ _ ((s.property.rank_iff _ _).mp lt)
          (mem_filter.mp hy).2⟩
      exact bad ((eq_of_subset_of_card_le le (by omega)).symm ▸ hy)
    have e := eq_of_subset_of_card_le sub (by omega)
    apply Bool.eq_iff_iff.mpr
    simpa [initialSet,cut] using (show x ∈ initialSet p ↔ x ∈ cut by rw [e])
  · intro e
    refine ⟨?_,?_⟩
    · simpa [initialSet,e,cut] using size
    · intro x y h
      simp only [e,decide_eq_true_eq]
      exact fun hy => lt_trans (s.property.rank_lt h) hy

variable (q : ℕ)
def format (s : Order d) (input : Domain d → A) :=
  ∃ w : Fin q → Bool, input ∘ s.property.numbering.symm = tape c n d w

def tracks (s : Order d) (input : Domain d → A) (p : Bool → Domain d → Bool) :=
  (∀ k, (initialSet (p k)).card = len n q k) ∧
  (∀ k x y, (x,y) ∈ s.val → p k y = true → p k x = true) ∧
  ∀ x, ∃ t, input x = c t ∧ ∀ k, p k x = flag t k

noncomputable def canonical (s : Order d) (k : Bool) (x : Domain d) :=
  decide ((s.property.numbering x).val < len n q k)

theorem tracks_iff (hn : n ≤ d+1) (hq : q ≤ d+1) (s : Order d)
    (input : Domain d → A) (p : Bool → Domain d → Bool) :
    tracks c n q s input p ↔ p = canonical n q s ∧ format c n q s input := by
  have size (k) := initialSet_iff (len n q k) (by cases k; exact hn; exact hq) s (p k)
  constructor
  · rintro ⟨sz,down,ok⟩
    have e : p = canonical n q s := funext fun k => funext ((size k).mp ⟨sz k,down k⟩)
    refine ⟨e,?_⟩
    choose t ht hf using ok
    let u (i : Domain d) := t (s.property.numbering.symm i)
    have flags (i : Domain d) (k) : flag (u i) k = decide (i.val < len n q k) := by
      simp [u,← hf,e,canonical]
    let w (i : Fin q) := (u ⟨i.val,i.isLt.trans_le hq⟩).2.getD false
    refine ⟨w,?_⟩
    funext i
    rw [Function.comp_apply,ht]
    apply congrArg c
    change u i = put n w i.val
    apply Prod.ext
    · exact flags i false
    · have b : (u i).2.isSome = decide (i.val < q) := flags i true
      by_cases h : i.val < q
      · simp only [put,dif_pos h,w,Fin.eta]
        cases a : (u i).2 <;> simp [a,h] at b ⊢
      · simp only [put,dif_neg h]
        cases a : (u i).2 <;> simp [a,h] at b ⊢
  · rintro ⟨e,w,hw⟩
    have both (k) := (size k).mpr (by intro x; rw [e]; rfl)
    refine ⟨fun k => (both k).1,fun k => (both k).2,?_⟩
    intro x
    refine ⟨put n w (s.property.numbering x).val,?_,?_⟩
    · simpa [tape] using congrFun hw (s.property.numbering x)
    · intro k
      rw [e,flag_put]
      rfl


variable (start : Q) (accept : Q → Prop) (r : Rule A Q)

def Winners (d : ℕ) :=
  accepts (fun w : Fin q → Bool => (⟨tape c n d w,0,start⟩ : Config _ A Q))
    (step shiftRank r) (fun x => accept x.state) d

def certified (d : ℕ) :=
  {z : Accepted start accept r d // ∃ w : Fin q → Bool, z.val = tape c n d w}

noncomputable def winnerEquiv (hq : q ≤ d+1) :
    Winners c n q start accept r d ≃ certified c n q start accept r d := by
  let F : Winners c n q start accept r d → certified c n q start accept r d :=
    fun w => ⟨⟨tape c n d w.val,w.property⟩,w.val,rfl⟩
  apply Equiv.ofBijective F
  constructor
  · intro w v e
    exact Subtype.ext (tape_injective c n hq (congrArg (fun z => z.val.val) e))
  · rintro ⟨⟨v,hv⟩,w,e⟩
    change v = tape c n d w at e
    subst v
    exact ⟨⟨w,hv⟩,rfl⟩

theorem grid_input (s : Order d) (z : Grids start accept r s) :
    (gridsEquiv start accept r s z).val = z.val.1 ∘ s.property.numbering.symm := rfl

end GraphCounts.Tableau.Tape.GridClause.Layout.Joint.Source.Certificate