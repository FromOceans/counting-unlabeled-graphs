import GraphCounts.ColoredClauses
import GraphCounts.MarkerGroups

/-! Relate numerical group tests to the very same named functions used by clauses. -/
namespace GraphCounts.Decode.Row.Colored
open Finset Tables Tableau
variable {J : Type} [Fintype J] {C : J → Type} [∀ j, Fintype (C j)]
variable {K : ℕ} {S : J → Finset ℕ} (bound : ∀ j, S j ⊆ range K)
variable {m : ℕ} [NeZero m]

noncomputable def selected (f : (j : J) → (↥(S j) → Fin m) → C j) (j : J) (v : C j) := by
  classical
  exact univ.filter fun x => f j x = v

theorem mem_selected (g : ((tables C S bound).layout m).Assignment) (j : J) (v : C j)
    (x : ↥(S j) → Fin m) :
    x ∈ selected (decode C S bound g) j v ↔
    castRow (schema_eq C S bound j) x ∈ (tables C S bound).rowFiber g
      (Fintype.equivFin J j) (group (K := K) C j v) := by
  classical
  simp only [selected,mem_filter,mem_univ,true_and,decode,Equiv.symm_apply_eq,rowFiber]
  exact Subtype.ext_iff

theorem selected_card {g n u} (fit : ((tables C S bound).layout m).Fits n u g)
    (j : J) (v : C j) :
    (selected (decode C S bound g) j v).card = u.cycles (group C j v) := by
  rw [← Tables.fiber_card fit _ _ (group_mem C S bound j v)]
  apply card_bij' (fun x _ => castRow (schema_eq C S bound j) x)
    (fun y _ => castRow (schema_eq C S bound j).symm y)
  · exact fun x => (mem_selected bound g j v x).mp
  · exact fun y => (mem_selected bound g j v (castRow (schema_eq C S bound j).symm y)).mpr
  · intros; rfl
  · intros; rfl

structure BinarySpec (C : J → Type) (S : J → Finset ℕ) where
  name : J
  value : C name
  left : ℕ
  right : ℕ
  ne : left ≠ right
  schema : S name = {left,right}

namespace BinarySpec
variable (p : BinarySpec C S)

noncomputable def compile : BinaryGroup (tables C S bound) m where
  table := Fintype.equivFin J p.name
  group := group C p.name p.value
  owned := group_mem C S bound p.name p.value
  left := p.left
  right := p.right
  distinct := p.ne
  schema := (schema_eq C S bound p.name).trans p.schema

noncomputable def read (f : (j : J) → (↥(S j) → Fin m) → C j) :=
  (selected f p.name p.value).image fun x => (extendRow _ x p.left,extendRow _ x p.right)

theorem read_eq (g : ((tables C S bound).layout m).Assignment) :
    p.read (decode C S bound g) = (p.compile bound).relation g := by
  have hl : p.left ∈ S p.name := by simp [p.schema]
  have hr : p.right ∈ S p.name := by simp [p.schema]
  have e := schema_eq C S bound p.name
  have eq (x : ↥(S p.name) → Fin m) :
      (p.compile bound (m := m)).endpoints (castRow e x) =
        (extendRow _ x p.left,extendRow _ x p.right) := by
    simp [BinaryGroup.endpoints,compile,extendRow,castRow,hl,hr,e]
  ext z
  simp only [read,BinaryGroup.relation,mem_image]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨_,(mem_selected bound g _ _ x).mp hx,eq x⟩
  · rintro ⟨y,hy,rfl⟩
    let x := castRow e.symm y
    exact ⟨x,(mem_selected bound g _ _ x).mpr hy,(eq x).symm⟩

theorem check_iff {g n u} (fit : ((tables C S bound).layout m).Fits n u g) :
    (p.compile bound (m := m)).check n u = true ↔
      ∃! f : PermN m, p.read (decode C S bound g) = graphOf f := by
  rw [p.read_eq bound g,BinaryGroup.check_iff _ fit]

end BinarySpec
open Mark.Joint

structure SizeSpec (C : J → Type) where
  name : J
  value : C name
  count : ℕ

variable {D : Type} {I : D → Type} [∀ d, Fintype (I d)]
variable (qs : (d : D) → Spec C S (I d)) (ds : List D)
variable (sz : List (SizeSpec C)) (bs : List (BinarySpec C S))

noncomputable def checks (m : ℕ) [NeZero m]
    (n : Fin (Fintype.card (Sigma C)+(K+K)) → ℕ) (u : Target (Fintype.card (Sigma C)+(K+K))) :=
  (ds.flatMap fun d => ((qs d).compile bound (m := m)).pairs).all (fun p => p.check u) &&
  sz.all (fun a => decide (u.cycles (group C a.name a.value) = a.count)) &&
  bs.all (fun p => (p.compile bound (m := m)).check n u)

def conditions (f : (j : J) → (↥(S j) → Fin m) → C j) :=
  (∀ d ∈ ds, (qs d).holds f) ∧
  (∀ a ∈ sz, (selected f a.name a.value).card = a.count) ∧
  ∀ p ∈ bs, ∃! perm : PermN m, p.read f = graphOf perm

theorem checks_iff {g n u} (fit : ((tables C S bound).layout m).Fits n u g) :
    checks bound qs ds sz bs m n u = true ↔
      conditions qs ds sz bs (decode C S bound g) := by
  simp only [checks,conditions,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,
    selected_card bound fit,BinarySpec.check_iff bound _ fit,and_assoc]
  apply and_congr_left
  intro _
  constructor
  · intro h d hd
    exact ((qs d).compile_iff bound g).mp fun p hp =>
      (p.check_iff fit).mp (h p (List.mem_flatMap.mpr ⟨d,hd,hp⟩))
  · intro h p hp
    obtain ⟨d,hd,mem⟩ := List.mem_flatMap.mp hp
    exact (p.check_iff fit).mpr (((qs d).compile_iff bound g).mpr (h d hd) p mem)

theorem count_checked [NeZero K] :
    let T := tables C S bound
    let test := fun n u => (T.scheme m).check n u && checks bound qs ds sz bs m n u
    ∀ (v : ↥(menuQueries (fun b : Accepted test (groupBudget m K) => sizes b.val)) → ℕ),
      (∀ z, v z = a z.val) →
      (T.layout m).countMenu (fun b : Accepted test (groupBudget m K) => sizes b.val)
        (fun b => target b.val) v =
      Nat.card {f : (j : J) → (↥(S j) → Fin m) → C j // conditions qs ds sz bs f} := by
  intro T test v hv
  rw [T.count_unbounded (checks bound qs ds sz bs m) v hv]
  apply Nat.card_congr
  apply Equiv.subtypeEquiv (Equiv.ofBijective _ (decode_bijective C S bound))
  intro g
  constructor
  · rintro ⟨n,u,pass,fit⟩
    exact (checks_iff bound qs ds sz bs fit).mp pass
  · intro h
    obtain ⟨n,u,fit⟩ := T.exists_fits g
    exact ⟨n,u,(checks_iff bound qs ds sz bs fit).mpr h,fit⟩

end GraphCounts.Decode.Row.Colored
