import GraphCounts.ClausePairs
import GraphCounts.LinkScores

/-! Interpret an actual binary data group as a relation and impose permutation
constraints together with the forbidden pairs used by projected clauses. -/
namespace GraphCounts.Decode.Row.Tables
open Finset Tableau Mark.Joint
variable {c t K m : ℕ} [NeZero m] {T : Tables c t K}

structure BinaryGroup (T : Tables c t K) (m : ℕ) [NeZero m] where
  table : Fin t
  group : Fin (c+(K+K))
  owned : group ∈ (T.layout m).groups (some table)
  left : ℕ
  right : ℕ
  distinct : left ≠ right
  schema : T.schema table = {left,right}

namespace BinaryGroup
variable (b : BinaryGroup T m)

def endpoints (x : ↥(T.schema b.table) → Fin m) : Fin m × Fin m :=
  (extendRow _ x b.left,extendRow _ x b.right)

theorem endpoints_injective : Function.Injective b.endpoints := by
  intro x y e
  have hl := congrArg Prod.fst e
  have hr := congrArg Prod.snd e
  funext a
  obtain ⟨a,ha⟩ := a
  have h : a = b.left ∨ a = b.right := by simpa [b.schema] using ha
  rcases h with rfl | rfl
  · simpa [endpoints,extendRow,ha] using hl
  · simpa [endpoints,extendRow,ha] using hr

noncomputable def relation (g : (T.layout m).Assignment) :=
  (T.rowFiber g b.table b.group).image b.endpoints

def check (n : Fin (c+(K+K)) → ℕ) (u : Target (c+(K+K))) :=
  decide (u.cycles b.group = m ∧ u.matrix b.group b.group =
    n b.group + u.cycles b.group*(u.cycles b.group-1))

theorem check_iff {n u g} (fit : (T.layout m).Fits n u g) :
    b.check n u = true ↔ ∃! f : PermN m, b.relation g = graphOf f := by
  let L := T.rowFiber g b.table b.group
  have order : (L.toList.map b.endpoints).Perm (b.relation g).toList := by
    apply (List.perm_ext_iff_of_nodup ((nodup_toList _).map b.endpoints_injective)
      (nodup_toList _)).mpr
    intro a
    simp [relation,L]
  let p := labelAt (common_ge m K)
  have eq (x : ↥(T.schema b.table) → Fin m) :
      code p (T.schema b.table) (extendRow _ x) = pairCode p b.left b.right (b.endpoints x) := by
    conv_lhs => arg 2; rw [b.schema]
    exact pairCode_eq p b.distinct _
  rw [check,decide_eq_true_eq]
  apply target_link_iff p (label_prime _) (label_injective _) b.distinct
    ((u.family_iff _).mpr fit)
  apply (T.fiber_perm g b.table b.group b.owned).trans
  simpa only [encoded,pairList,eq,List.map_map,Function.comp_def,L,p] using
    order.map (pairCode p b.left b.right)

end BinaryGroup
/-- One numerical predicate counts assignments satisfying every projected
clause while each designated binary group is the graph of a permutation. -/
theorem count_clauses_permutations [NeZero K] {D : Type} {Atoms : D → Type}
    [∀ d, Fintype (Atoms d)] (qs : (d : D) → Clause T m (Atoms d)) (ds : List D)
    (bs : List (BinaryGroup T m)) :
    let extra := fun n u => (ds.flatMap (fun d => (qs d).pairs)).all (fun p => p.check u)
      && bs.all (fun b => b.check n u)
    ∀ (v : ↥(menuQueries (fun b : Accepted (fun n u => (T.scheme m).check n u && extra n u)
      (groupBudget m K) => sizes b.val)) → ℕ), (∀ z, v z = a z.val) →
    (T.layout m).countMenu (fun b : Accepted (fun n u => (T.scheme m).check n u && extra n u)
      (groupBudget m K) => sizes b.val) (fun b => target b.val) v =
      Nat.card {g : (T.layout m).Assignment //
        (∀ d ∈ ds, ∀ x i, ((qs d).label.symm (Clause.readLabel g (qs d).whole x)).val i =
          ((qs d).bit i).symm (Clause.readLabel g ((qs d).part i)
            (fun a => x ⟨a.val,(qs d).sub i a.property⟩))) ∧
        ∀ b ∈ bs, ∃! f : PermN m, b.relation g = graphOf f} := by
  intro extra v hv
  rw [T.count_unbounded extra v hv]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro g
  constructor
  · rintro ⟨n,u,h,fit⟩
    obtain ⟨hc,hb⟩ := Bool.and_eq_true_iff.mp h
    refine ⟨fun d hd => ((qs d).valid_iff g).mp (fun p hp => (p.check_iff fit).mp ?_),
      fun b hb' => (b.check_iff fit).mp (List.all_eq_true.mp hb b hb')⟩
    exact List.all_eq_true.mp hc p (List.mem_flatMap.mpr ⟨d,hd,hp⟩)
  · rintro ⟨hc,hb⟩
    obtain ⟨n,u,fit⟩ := T.exists_fits g
    refine ⟨n,u,Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr ?_,
      List.all_eq_true.mpr (fun b h => (b.check_iff fit).mpr (hb b h))⟩,fit⟩
    intro p hp
    obtain ⟨d,hd,hm⟩ := List.mem_flatMap.mp hp
    exact (p.check_iff fit).mpr (((qs d).valid_iff g).mpr (hc d hd) p hm)

end GraphCounts.Decode.Row.Tables
