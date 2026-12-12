import GraphCounts.NamedGroups
import GraphCounts.DistinctLinks
import GraphCounts.TriangleScores

/-! Add a truth partition for each ordered triple of distinct roles to the grid.
The link colors are shared by the triangle and grid copy clauses. -/
namespace GraphCounts.Tableau.Tape.GridClause.Layout.Joint
open Finset Decode.Row Colored Triangle
variable {A Q : Type} {m : ℕ}

abbrev Triple := {z : Fin 6 × Fin 6 × Fin 6 //
  z.1 ≠ z.2.1 ∧ z.2.1 ≠ z.2.2 ∧ z.1 ≠ z.2.2}
abbrev Pair := {z : Fin 6 × Fin 6 // z.1 ≠ z.2}
abbrev Key (A Q : Type) := Name A Q ⊕ Triple

def support (z : Triple) : Finset ℕ := {z.val.1.val,z.val.2.1.val,z.val.2.2.val}

def fields : Key A Q → Finset ℕ
  | .inl j => schema j
  | .inr z => support z

theorem limited (j : Key A Q) : fields j ⊆ range 6 := by
  rcases j with j | z
  · exact bound j
  · intro x hx
    simp only [fields,support,mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact mem_range.mpr z.val.1.isLt
    · exact mem_range.mpr z.val.2.1.isLt
    · exact mem_range.mpr z.val.2.2.isLt

variable (start : Q) (accept : Q → Prop) (r : Rule A Q)

def colors : Key A Q → Type
  | .inl j => color start accept r j
  | .inr _ => {v // Triangle.allowed v}

noncomputable instance [Fintype A] [Fintype Q] (j : Key A Q) :
    Fintype (colors start accept r j) := by
  classical
  cases j <;> unfold colors <;> infer_instance

def fromRole (z : Triple) : Triangle.Edge → Fin 6
  | .yz => z.val.2.1
  | _ => z.val.1

def toRole (z : Triple) : Triangle.Edge → Fin 6
  | .xy => z.val.2.1
  | _ => z.val.2.2

def triangle (z : Triple) : Spec (colors start accept r) fields Triangle.Edge where
  whole := .inr z
  part e := .inl (.link (fromRole z e) (toRole z e))
  sub e := by
    intro x hx
    simp only [fields,schema,mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl <;> cases e <;> simp [fields,support,fromRole,toRole]
  allow := Triangle.allowed
  label := Equiv.refl _
  bit _ := Equiv.refl _

def diagonal (m : ℕ) (i : Fin 6) : SizeSpec (colors start accept r) :=
  ⟨.inl (.link i i),true,m⟩

def off (p : Pair) : BinarySpec (colors start accept r) fields where
  name := .inl (.link p.val.1 p.val.2)
  value := true
  left := p.val.1.val
  right := p.val.2.val
  ne := fun e => p.property (Fin.ext e)
  schema := rfl

abbrev Rows (m : ℕ) := (j : Key A Q) → (↥(fields j) → Fin m) → colors start accept r j
variable (f : Rows start accept r m)

def links : LinkRows m := fun i j => f (.inl (.link i j))

theorem off_read [NeZero m] (p : Pair) :
    (off start accept r p).read f = readLinks (links start accept r f) p.val.1 p.val.2 := by
  let i := p.val.1
  let j := p.val.2
  have ne : j.val ≠ i.val := fun e => p.property (Fin.ext e.symm)
  let l := links start accept r f
  ext ⟨x,y⟩
  rw [BinarySpec.read,mem_image]
  constructor
  · rintro ⟨z,hz,e⟩
    change (extendRow {i.val,j.val} z i.val,extendRow {i.val,j.val} z j.val) = (x,y) at e
    simp only [selected,mem_filter,mem_univ,true_and] at hz
    have h : writeLinks (readLinks l) i j z = true := by rw [write_read]; exact hz
    simp only [writeLinks,decide_eq_true_eq] at h
    simp [extendRow] at e
    rw [← e.1,← e.2]
    exact h
  · intro h
    let z : ↥({i.val,j.val} : Finset ℕ) → Fin m := fun a => if a.val = i.val then x else y
    refine ⟨z,?_,?_⟩
    · simp only [selected,mem_filter,mem_univ,true_and]
      exact (mem_filter.mp h).2.2
    · change (extendRow _ z i.val,extendRow _ z j.val) = (x,y)
      simp [extendRow,z,ne]

theorem diagonal_iff [NeZero m] (i : Fin 6) :
    (selected f (diagonal start accept r m i).name (diagonal start accept r m i).value).card = m ↔
      readLinks (links start accept r f) i i = graphOf 1 := by
  let U : Finset ℕ := {i.val,i.val}
  let l := links start accept r f
  have hc : Fintype.card (↥U → Fin m) = m := by simp [U]
  change (selected f (.inl (.link i i)) true).card = m ↔ readLinks l i i = _
  have all : (selected f (.inl (.link i i)) true).card = m ↔
      ∀ z : ↥U → Fin m, l i i z = true := by
    have eq := Finset.card_eq_iff_eq_univ (s := selected f (.inl (.link i i)) true)
    erw [hc] at eq
    rw [eq,Finset.eq_univ_iff_forall]
    simp only [selected,mem_filter,mem_univ,true_and]
    rfl
  rw [all]
  constructor
  · intro h
    ext ⟨x,y⟩
    simp [readLinks,graph_mem,h]
  · intro h z
    have eq := congrFun (congrFun (congrFun (write_read l) i) i) z
    rw [← eq,writeLinks,h]
    simp [graph_mem]

theorem edge_mem (z : Triple) (e : Triangle.Edge) (x : ↥(support z) → Fin m) :
    let q := triangle start accept r z
    let a := fromRole z e
    let b := toRole z e
    let y : ↥({a.val,b.val} : Finset ℕ) → Fin m := fun c => x ⟨c.val,q.sub e c.property⟩
    (q.bit e).symm (f (q.part e) y) = true ↔
      (y ⟨a.val,by simp⟩,y ⟨b.val,by simp⟩) ∈ readLinks (links start accept r f) a b := by
  intro q a b y
  change links start accept r f a b y = true ↔ _
  conv_lhs => rw [← write_read (links start accept r f)]
  simp only [writeLinks,decide_eq_true_eq]

def bits (z : Triple) (x : ↥(support z) → Fin m) (e : Triangle.Edge) :=
  let q := triangle start accept r z
  (q.bit e).symm (f (q.part e) (fun a => x ⟨a.val,q.sub e a.property⟩))

theorem bits_iff :
    (∀ z x, Triangle.allowed (bits start accept r f z x)) ↔
      DistinctTriangles (readLinks (links start accept r f)) := by
  have h (z : Triple) (x : ↥(support z) → Fin m) (e : Triangle.Edge) :
      bits start accept r f z x e = true ↔
        (x ⟨(fromRole z e).val,(triangle start accept r z).sub e (by simp [triangle,fields,schema])⟩,
         x ⟨(toRole z e).val,(triangle start accept r z).sub e (by simp [triangle,fields,schema])⟩) ∈
         readLinks (links start accept r f) (fromRole z e) (toRole z e) :=
    edge_mem start accept r f z e x
  simp only [Triangle.allowed,h]
  constructor
  · intro all i j k ij jk ik x y w
    let z : Triple := ⟨(i,j,k),ij,jk,ik⟩
    let u : ↥(support z) → Fin m :=
      fun a => if a.val = i.val then x else if a.val = j.val then y else w
    have ji : j.val ≠ i.val := fun e => ij (Fin.ext e.symm)
    have ki : k.val ≠ i.val := fun e => ik (Fin.ext e.symm)
    have kj : k.val ≠ j.val := fun e => jk (Fin.ext e.symm)
    simpa [fromRole,toRole,u,z,ji,ki,kj] using all z u
  · intro all z x
    exact all _ _ _ z.property.1 z.property.2.1 z.property.2.2 _ _ _

theorem links_valid [NeZero m]
    (diag : ∀ i, (selected f (diagonal start accept r m i).name
      (diagonal start accept r m i).value).card = m)
    (perms : ∀ p, ∃! perm : PermN m, (off start accept r p).read f = graphOf perm)
    (tri : ∀ z, (triangle start accept r z).holds f) :
    ∃ s : LocalLinks m, readLinks (links start accept r f) = s.val := by
  refine ⟨⟨_,fun i => (diagonal_iff start accept r f i).mp (diag i),?_,?_⟩,rfl⟩
  · intro i j ne
    have e := perms ⟨(i,j),ne⟩
    rw [off_read] at e
    exact (matching_iff _).mpr e
  · apply (bits_iff start accept r f).mp
    intro z x
    have eq : (f (.inr z) x : {v // Triangle.allowed v}).val = bits start accept r f z x :=
      funext (tri z x)
    rw [← eq]
    exact (f (.inr z) x : {v // Triangle.allowed v}).property

abbrev TriLabels (m : ℕ) := (z : Triple) → (↥(support z) → Fin m) → {v // Triangle.allowed v}

def replaceTriangles (labels : TriLabels m) : Rows start accept r m
  | .inl j => f (.inl j)
  | .inr z => labels z

theorem triangle_extension :
    DistinctTriangles (readLinks (links start accept r f)) ↔
      ∃! labels : TriLabels m, ∀ z, (triangle start accept r z).holds
        (replaceTriangles start accept r f labels) := by
  rw [← bits_iff]
  constructor
  · intro all
    refine ⟨fun z x => ⟨_,all z x⟩,fun _ _ _ => rfl,?_⟩
    intro labels h
    funext z x
    exact Subtype.ext (funext (h z x))
  · rintro ⟨labels,h,_⟩ z x
    have eq : (labels z x).val = bits start accept r f z x := funext (h z x)
    rw [← eq]
    exact (labels z x).property

variable [Fintype A] [Fintype Q]
abbrev Index (A Q : Type) := Option (Atom A Q) ⊕ Triple

def args : Index A Q → Type
  | .inl i => indices i
  | .inr _ => Triangle.Edge

instance (j : Index A Q) : Fintype (args j) := by
  cases j <;> unfold args <;> infer_instance

def liftSpec {I : Type} (q : Spec (color start accept r) schema I) :
    Spec (colors start accept r) fields I where
  whole := .inl q.whole
  part i := .inl (q.part i)
  sub := q.sub
  allow := q.allow
  label := q.label
  bit := q.bit

def program : (j : Index A Q) → Spec (colors start accept r) fields (args j)
  | .inl i => liftSpec start accept r (specs start accept r i)
  | .inr z => triangle start accept r z

open Decode.Row.Tables Mark.Joint
variable (m : ℕ) [NeZero m]

noncomputable def test :=
  checks limited (program start accept r) univ.toList
    (univ.toList.map (diagonal start accept r m)) (univ.toList.map (off start accept r)) m

def valid (g : Rows start accept r m) :=
  (∀ j, (program start accept r j).holds g) ∧
  (∀ i, (selected g (diagonal start accept r m i).name
    (diagonal start accept r m i).value).card = m) ∧
  ∀ p, ∃! perm : PermN m, (off start accept r p).read g = graphOf perm

theorem count_joint :
    let T := tables (colors start accept r) fields limited
    let pass := fun n u => (T.scheme m).check n u && test start accept r m n u
    ∀ (v : ↥(menuQueries (fun b : Accepted pass (groupBudget m 6) => sizes b.val)) → ℕ),
      (∀ z, v z = GraphCounts.a z.val) →
      (T.layout m).countMenu (fun b : Accepted pass (groupBudget m 6) => sizes b.val)
        (fun b => target b.val) v =
        Nat.card {g : Rows start accept r m // valid start accept r m g} := by
  intro T pass v hv
  refine (count_checked limited (program start accept r) univ.toList
    (univ.toList.map (diagonal start accept r m)) (univ.toList.map (off start accept r)) v hv).trans ?_
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro g
  simp only [conditions,valid,List.forall_mem_map,mem_toList,mem_univ,forall_const]
  rfl

omit [Fintype A] [Fintype Q] in
theorem valid_links (g : Rows start accept r m) (hg : valid start accept r m g) :
    ∃ s : LocalLinks m, readLinks (links start accept r g) = s.val :=
  links_valid start accept r g hg.2.1 hg.2.2 (fun z => hg.1 (.inr z))

theorem joint_queries :
    let T := tables (colors start accept r) fields limited
    let pass := fun n u => (T.scheme m).check n u && test start accept r m n u
    (menuQueries (fun b : Accepted pass (groupBudget m 6) => sizes b.val)).card ≤
      queryBudget m 6 (Fintype.card (Sigma (colors start accept r))) := by
  intro T pass
  exact T.queries_le (test start accept r m)

end GraphCounts.Tableau.Tape.GridClause.Layout.Joint
