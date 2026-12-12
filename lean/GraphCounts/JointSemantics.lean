import GraphCounts.LinkLayout

/-! Identify the grid and copy part of a joint assignment with its typed
truth partitions, and decode each coherent family of link rows. -/
namespace GraphCounts.Tableau.Tape.GridClause.Layout.Joint
open Finset Decode.Row Colored

def role (a : ℕ) : Role 5 := ⟨a % 6,Nat.mod_lt _ (by decide)⟩

theorem role_val (i : Fin 6) : role i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)

variable {A Q : Type} {m : ℕ} (start : Q) (accept : Q → Prop) (r : Rule A Q)
variable (f : Rows start accept r m) (L : Links m 5)

def linkData (L : Links m 5) := writeLinks (fun i j => graphOf (L.val i j))

theorem linkData_read : readLinks (linkData L) = fun i j => graphOf (L.val i j) := by
  have h : DistinctTriangles (fun i j => graphOf (L.val i j)) :=
    fun i j l _ _ _ => (graphs_coherent L.val).mpr L.property i j l
  exact read_write ⟨_,fun i => by rw [link_self],fun i j _ => graph_matching (L.val i j),h⟩

theorem valid_linkData [NeZero m] (hf : valid start accept r m f) :
    ∃! L : Links m 5, links start accept r f = linkData L := by
  obtain ⟨s,hs⟩ := valid_links start accept r m f hf
  have all (i j) : Matching (s.val i j) := by
    by_cases e : i = j
    · subst j
      rw [s.property.1]
      exact graph_matching _
    exact s.property.2.1 i j e
  choose p hp using fun i j => ((matching_iff _).mp (all i j)).exists
  have e : s.val = fun i j => graphOf (p i j) := funext fun i => funext (hp i)
  have tri := s.property.2.2
  rw [e] at tri
  have pd (i) : p i i = 1 := ((matching_iff _).mp (all i i)).unique (hp i i) (s.property.1 i)
  refine ⟨⟨p,coherent_of_distinct p pd tri⟩,?_,?_⟩
  · exact (write_read _).symm.trans (congrArg writeLinks (hs.trans e))
  · intro M hM
    rw [hM,linkData_read] at hs
    apply Subtype.ext
    funext i j
    exact ((matching_iff _).mp (all i j)).unique (congrFun (congrFun hs.symm i) j) (hp i j)

abbrev src (i : Atom A Q) : (↥(home i) → Fin m) → Bool := f (.inl (.src i))
abbrev occ (i : Atom A Q) : (↥(coords i) → Fin m) → Bool := f (.inl (.occurrence i))

theorem copy_bits (hl : links start accept r f = linkData L)
    (i : Atom A Q) (x : ↥(home i ∪ coords i) → Fin m) (j : Bool ⊕ ↥(home i)) :
    let q := liftSpec start accept r (copySpec start accept r i)
    (q.bit j).symm (f (q.part j) (fun a => x ⟨a.val,q.sub j a.property⟩)) =
      (restriction _ _ (CopyClause.sub (place i))).truth
        (CopyClause.atom (place i) L role (src start accept r f i) (occ start accept r f i)) x j := by
  rcases j with (_|_) | a
  · rfl
  · rfl
  · let b := place i a
    let u : Fin 6 := ⟨a.val,mem_range.mp (bounded i (mem_union_left _ a.property))⟩
    let v : Fin 6 := ⟨b.val,mem_range.mp (bounded i (mem_union_right _ b.property))⟩
    let z : ↥({u.val,v.val} : Finset ℕ) → Fin m := fun c =>
      x ⟨c.val,CopyClause.sub (place i) (.inr a) c.property⟩
    change links start accept r f u v z = decide (L.val (role u.val) (role v.val)
      (z ⟨u.val,by simp⟩) = z ⟨v.val,by simp⟩)
    rw [hl,role_val,role_val]
    simp [linkData,writeLinks,graph_mem]

theorem copy_holds_iff (hl : links start accept r f = linkData L) (i : Atom A Q) :
    (program start accept r (.inl (some i))).holds f ↔
      (restriction _ _ (CopyClause.sub (place i))).Consistent
        (CopyClause.atom (place i) L role (src start accept r f i) (occ start accept r f i))
        CopyClause.allow (f (.inl (.guard i))) := by
  rw [Projection.consistent_iff]
  constructor
  · intro h x
    funext j
    exact (h x j).trans (copy_bits start accept r f L hl i x j)
  · intro h x j
    exact (congrFun (h x) j).trans (copy_bits start accept r f L hl i x j).symm

theorem grid_holds_iff :
    (program start accept r (.inl none)).holds f ↔
      (restriction _ _ GridClause.sub).Consistent (occ start accept r f)
        (allow start accept r) (f (.inl .grid)) := by
  rw [Projection.consistent_iff]
  exact ⟨fun h x => funext (h x),fun h x i => congrFun (h x) i⟩

theorem forced_occ (hl : links start accept r f = linkData L)
    (hc : ∀ i, (program start accept r (.inl (some i))).holds f) (i : Atom A Q) :
    copyGuard L role (place i) (src start accept r f i) (occ start accept r f i) := by
  rw [← CopyClause.projected_iff _ _ _ _ _ (separated i)]
  intro x
  have e := (copy_holds_iff start accept r f L hl i).mp (hc i)
  rw [← (Projection.consistent_iff _ _ _ _).mp e x]
  exact (f (.inl (.guard i)) x).property

variable {d : ℕ} (input : Fin (d+1) → A) (rows : Fin (d+1) → Fin (d+1) → Cell A Q)
    (b : Markers (d+1)) (g : Rows start accept r (d+1)) (P : Links (d+1) 5)

theorem grid_sound (hg : valid start accept r (d+1) g)
    (hl : links start accept r g = linkData P)
    (hs : src start accept r g = sourceTable input rows b P 0 role) :
    boundaryGrid id start accept r b b input rows := by
  have guard := forced_occ start accept r g P hl (fun i => hg.1 (.inl (some i)))
  rw [hs] at guard
  have eq := (copies_iff input rows b P 0 role _).mp guard
  have h := (grid_holds_iff start accept r g).mp (hg.1 (.inl none))
  rw [eq] at h
  rw [← projected_iff,← projected_transport P 0 role]
  intro x
  rw [← (Projection.consistent_iff _ _ _ _).mp h x]
  exact (g (.inl .grid) x).property

theorem valid_ext [NeZero m] (g : Rows start accept r m)
    (hf : valid start accept r m f) (hg : valid start accept r m g)
    (hl : links start accept r f = links start accept r g)
    (hs : src start accept r f = src start accept r g) : f = g := by
  obtain ⟨M,hm,_⟩ := valid_linkData start accept r f hf
  have hn := hl.symm.trans hm
  have guards (i : Atom A Q) :
      (occ start accept r f i, f (.inl (.guard i))) =
      (occ start accept r g i, g (.inl (.guard i))) := by
    have a := (copy_holds_iff start accept r f M hm i).mp (hf.1 (.inl (some i)))
    have b' := (copy_holds_iff start accept r g M hn i).mp (hg.1 (.inl (some i)))
    rw [← hs] at b'
    exact (CopyClause.unique_pair (place i) M role (src start accept r f i)
      (separated i)).unique a b'
  have ho : occ start accept r f = occ start accept r g :=
    funext fun i => congrArg Prod.fst (guards i)
  funext j
  rcases j with j | z
  · cases j with
    | grid =>
      have a := (grid_holds_iff start accept r f).mp (hf.1 (.inl none))
      have b' := (grid_holds_iff start accept r g).mp (hg.1 (.inl none))
      rw [← ho] at b'
      funext x
      apply Subtype.ext
      exact ((Projection.consistent_iff _ _ _ _).mp a x).trans
        ((Projection.consistent_iff _ _ _ _).mp b' x).symm
    | guard i => exact congrArg Prod.snd (guards i)
    | occurrence i => exact congrFun ho i
    | src i => exact congrFun hs i
    | link i j => exact congrFun (congrFun hl i) j
  · funext x
    apply Subtype.ext
    funext e
    refine (hf.1 (.inr z) x e).trans (Eq.trans ?_ (hg.1 (.inr z) x e).symm)
    exact congrFun (congrFun (congrFun hl (fromRole z e)) (toRole z e)) _

theorem grid_complete (legal : boundaryGrid id start accept r b b input rows) :
    ∃! g : Rows start accept r (d+1), valid start accept r (d+1) g ∧
      links start accept r g = linkData P ∧
      src start accept r g = sourceTable input rows b P 0 role := by
  obtain ⟨⟨o,v⟩,⟨guards,hv⟩,_⟩ :=
    (grid_iff_copies input rows b P 0 role start accept r).mp legal
  choose labels hl using fun i =>
    ((CopyClause.unique_extension _ _ _ _ _ (separated i)).mp (guards i)).exists
  let seed : Rows start accept r (d+1)
    | .inl .grid => v
    | .inl (.occurrence i) => o i
    | .inl (.src i) => sourceTable input rows b P 0 role i
    | .inl (.guard i) => labels i
    | .inl (.link i j) => linkData P i j
    | .inr _ => fun _ => ⟨fun _ => false,by simp [Triangle.allowed]⟩
  have tri : DistinctTriangles (readLinks (links start accept r seed)) := by
    change DistinctTriangles (readLinks (linkData P))
    rw [linkData_read]
    exact fun i j k _ _ _ => (graphs_coherent P.val).mpr P.property i j k
  obtain ⟨ts,ht,_⟩ := (triangle_extension start accept r seed).mp tri
  let g := replaceTriangles start accept r seed ts
  have gl : links start accept r g = linkData P := rfl
  have gs : src start accept r g = sourceTable input rows b P 0 role := rfl
  have vg : valid start accept r (d+1) g := by
    refine ⟨?_,?_,?_⟩
    · rintro ((_ | i) | z)
      · exact (grid_holds_iff start accept r g).mpr hv
      · exact (copy_holds_iff start accept r g P gl i).mpr (hl i)
      · exact ht z
    · intro i
      rw [diagonal_iff,gl,linkData_read]
      exact congrArg graphOf (link_self P i)
    · intro p
      rw [off_read,gl,linkData_read,← matching_iff]
      exact graph_matching _
  refine ⟨g,⟨vg,gl,gs⟩,?_⟩
  rintro a ⟨ha,al,asrc⟩
  exact valid_ext start accept r a g ha vg (al.trans gl.symm) (asrc.trans gs.symm)

end GraphCounts.Tableau.Tape.GridClause.Layout.Joint
