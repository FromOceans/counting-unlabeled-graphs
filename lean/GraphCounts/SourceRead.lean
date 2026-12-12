import GraphCounts.SourceRules

/-! Interpret physical rows on the common domain and count the three marker
fibres by explicit bijections. -/
namespace GraphCounts.Tableau.Tape.GridClause.Layout.Joint.Source
open Finset Decode.Row Colored
variable {A Q : Type} {d : ℕ}
abbrev Domain (d : ℕ) := Fin (d+1)
abbrev Row (d : ℕ) (S : Finset ℕ) := ↥S → Domain d

def pair (i j : ℕ) (ne : i ≠ j) :
    Domain d × Domain d ≃ Row d {i,j} where
  toFun p a := if a.val = i then p.1 else p.2
  invFun x := (x ⟨i,by simp⟩,x ⟨j,by simp⟩)
  left_inv p := by simp [Ne.symm ne]
  right_inv x := by
    funext a
    rcases a with ⟨a,h⟩
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl | rfl <;> simp [Ne.symm ne]

def single : Domain d ≃ Row d {4} where
  toFun x _ := x
  invFun x := x ⟨4,by simp⟩
  left_inv _ := rfl
  right_inv x := by
    funext a
    exact congrArg x (Subtype.ext (mem_singleton.mp a.property).symm)

def supportOf (i : Slot) : Finset ℕ := {(left i).val,(right i).val}
def slotPair (i : Slot) : Domain d × Domain d ≃ Row d (supportOf i) :=
  pair _ _ (by cases i <;> decide)

abbrev Aux (d : ℕ) := (i : Slot) → Row d (supportOf i) → Bool
variable (L : Links (d+1) 5)
def common (S : Finset ℕ) : Row d S ≃ Row d S := renameRow L 0 role S

def decodeAux : Aux d ≃ (Slot → PairFn d Bool) where
  toFun a i x y := a i (common L _ (slotPair i (x,y)))
  invFun p i z :=
    let t := (slotPair i).symm ((common L _).symm z)
    p i t.1 t.2
  left_inv a := by funext i z; simp
  right_inv p := by funext i x y; simp

variable (start : Q) (accept : Q → Prop) (r : Rule A Q)
variable (g : Rows start accept r (d+1))

def read : PairFn d (Atom A Q → Bool) := fun x y i =>
  src start accept r g i (common L _ (fun a => if a.val = 4 then x else y))

def readNext : PairFn d Bool := fun x y =>
  occ start accept r g .nextTime (common L _ (pair 0 1 (by decide) (x,y)))

theorem read_uniform : uniform (read L start accept r g) := by
  intro x y
  have e (a : ↥({4} : Finset ℕ)) : (if a.val = 4 then x else y) =
      (if a.val = 4 then x else x) := by simp [mem_singleton.mp a.property]
  exact ⟨congrArg (src start accept r g .firstTime) (congrArg (common L _) (funext e)),
    congrArg (src start accept r g .lastTime) (congrArg (common L _) (funext e)),
    fun a => congrArg (src start accept r g (.input a)) (congrArg (common L _) (funext e))⟩

theorem read_iff (w : Data A Q d) (b : Markers (d+1)) :
    read L start accept r g = pattern w b ↔
    src start accept r g = sourceTable w.1 w.2 b L 0 role := by
  constructor
  · intro h
    funext i z
    obtain ⟨x,rfl⟩ := (common L (home i)).surjective z
    have cover : ∃ u v : Domain d, (fun a : ↥(home i) => if a.val = 4 then u else v) = x := by
      have two : home i = {4} ∨ home i = storage := by cases i <;> simp [home]
      generalize home i = S at x two ⊢
      rcases two with rfl | rfl
      · obtain ⟨u,rfl⟩ := single.surjective x
        exact ⟨u,u,by funext a; simp [single]⟩
      · obtain ⟨⟨u,v⟩,rfl⟩ := (pair 4 5 (by decide)).surjective x
        exact ⟨u,v,rfl⟩
    obtain ⟨u,v,rfl⟩ := cover
    simpa only [read,pattern,sourceTable,transported,common,Equiv.symm_apply_apply]
      using congrFun (congrFun (congrFun h u) v) i
  · intro hs
    funext x y i
    unfold read
    rw [hs]
    simp only [sourceTable,transported,common,Equiv.symm_apply_apply,pattern]

theorem next_iff (hg : valid start accept r (d+1) g)
    (hl : links start accept r g = linkData L) (w : Data A Q d) (b : Markers (d+1))
    (hs : src start accept r g = sourceTable w.1 w.2 b L 0 role) :
    readNext L start accept r g = table b.succ := by
  have h := forced_occ start accept r g L hl (fun i => hg.1 (.inl (some i)))
  rw [hs] at h
  have e := (copies_iff w.1 w.2 b L 0 role _).mp h
  funext x y
  unfold readNext
  rw [e]
  simp [transported,common,atom,pair,table]



theorem count_filter {X Y : Type} [Fintype X] [Fintype Y] (p : X → Bool) (q : Y → Bool)
    (e : X ≃ Y) (h : ∀ x, p x = q (e x)) :
    (univ.filter fun x => p x = true).card = (univ.filter fun y => q y = true).card := by
  apply card_bij' (fun x _ => e x) (fun y _ => e.symm y)
  · intro x hx
    simpa [h] using hx
  · intro y hy
    simpa [h] using hy
  · exact fun _ _ => e.symm_apply_apply _
  · exact fun _ _ => e.apply_symm_apply _

noncomputable def number (i : Atom A Q) :=
  (selected g (.inl (.src i)) true).card

theorem size_iff : sizes (read L start accept r g) ↔
    number start accept r g .firstTime = 1 ∧ number start accept r g .lastTime = 1 ∧
    number start accept r g .nextTime = d := by
  have a : (mark (read L start accept r g)).first.card = number start accept r g .firstTime := by
    unfold number selected
    convert count_filter (fun x => read L start accept r g x x .firstTime) (src start accept r g .firstTime) (single.trans (common L _)) ?_ using 1
    all_goals try {apply congrArg Finset.card; ext; simp [src]}
    intro x
    simp [read,single]
    rfl
  have b : (mark (read L start accept r g)).last.card = number start accept r g .lastTime := by
    unfold number selected
    convert count_filter (fun x => read L start accept r g x x .lastTime) (src start accept r g .lastTime) (single.trans (common L _)) ?_ using 1
    all_goals try {apply congrArg Finset.card; ext; simp [src]}
    intro x
    simp [read,single]
    rfl
  have c : (mark (read L start accept r g)).succ.card = number start accept r g .nextTime := by
    unfold number selected
    convert count_filter (fun x => read L start accept r g x.1 x.2 .nextTime) (src start accept r g .nextTime)
      ((pair 4 5 (by decide)).trans (common L _)) ?_ using 1
    all_goals try {apply congrArg Finset.card; ext; simp [src]}
    exact fun _ => rfl
  rw [sizes,a,b,c]

def passes (a : Aux d) :=
  sizes (read L start accept r g) ∧
    localTests (read L start accept r g) (decodeAux L a) (readNext L start accept r g)

theorem passes_iff (hg : valid start accept r (d+1) g) (hl : links start accept r g = linkData L)
    (a : Aux d) : passes L start accept r g a ↔
      ∃ (s : Order d) (w : Data A Q d),
        src start accept r g = sourceTable w.1 w.2 (markers s.property) L 0 role ∧
        decodeAux L a = fun _ => table s.val := by
  constructor
  · rintro ⟨sz,h⟩
    obtain ⟨s,w,e,t⟩ := sound _ _ _ h (read_uniform L start accept r g) sz
    refine ⟨s,w,(read_iff L start accept r g w _).mp e,?_⟩
    funext i
    exact (table_rel _).symm.trans (congrArg table (t i))
  · rintro ⟨s,w,e,t⟩
    rw [passes,(read_iff L start accept r g w _).mpr e,t,next_iff L start accept r g hg hl w _ e]
    exact complete w s

theorem passes_unique (hg : valid start accept r (d+1) g) (hl : links start accept r g = linkData L)
    (a b : Aux d) (ha : passes L start accept r g a) (hb : passes L start accept r g b) :
    a = b := by
  obtain ⟨s,w,hs,ea⟩ := (passes_iff L start accept r g hg hl a).mp ha
  obtain ⟨t,z,ht,eb⟩ := (passes_iff L start accept r g hg hl b).mp hb
  have eq := order_ext s t (source_ext L w z _ _ (hs.symm.trans ht)).2
  subst t
  exact (decodeAux L).injective (ea.trans eb.symm)

end GraphCounts.Tableau.Tape.GridClause.Layout.Joint.Source
