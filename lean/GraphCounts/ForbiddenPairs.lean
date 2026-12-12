import GraphCounts.ColoredTables

/-! Count simultaneous relation assignments subject to forbidden pairs of
labels on rows that agree on every shared coordinate. -/
namespace GraphCounts.Decode.Row.Tables
open Finset Mark Mark.Joint
variable {c t K m : ℕ} [NeZero m] (T : Tables c t K)

theorem exists_fits (g : (T.layout m).Assignment) :
    ∃ n u, (T.layout m).Fits n u g := by
  let R := (T.layout m).encode g
  let L := lists R
  refine ⟨fun i => (R i).sum,
    ⟨fun i => (L i).length,fun i => (L i).count 1,fun i j => G (L i) (L j),
      fun _ _ => G_symm _ _⟩,?_,fun _ => rfl,fun _ => rfl,fun _ _ => rfl⟩
  intro i
  refine ⟨?_,rfl⟩
  intro x hx
  change x ∈ (T.layout m).encode g i at hx
  unfold Layout.encode at hx
  split at hx
  · change x ∈ (initialPrimes (cutoff m c K i)).val at hx
    exact Nat.Prime.pos ((mem_filter.mp (Finset.mem_val.mp hx)).2 : Nat.Prime x)
  · obtain ⟨y,_,rfl⟩ := mem_image.mp (mem_filter.mp (Finset.mem_val.mp hx)).1
    exact prod_pos fun _ _ => (label_prime (common_ge m K) _).pos

structure ForbiddenPair where
  left : Fin t
  right : Fin t
  a : Fin (c+(K+K))
  b : Fin (c+(K+K))
  ha : a ∈ (T.layout m).groups (some left)
  hb : b ∈ (T.layout m).groups (some right)

namespace ForbiddenPair
variable {T} (p : T.ForbiddenPair (m := m))

def check (u : Target (c+(K+K))) : Bool :=
  decide (u.matrix p.a p.b / floorProduct (fun j => (searchBand (commonRadius m K) m j).1)
    (T.schema p.left ∩ T.schema p.right) = 0)

def valid (g : (T.layout m).Assignment) : Prop :=
  ∀ x ∈ T.rowFiber g p.left p.a, ∀ y ∈ T.rowFiber g p.right p.b,
    ¬ ∀ j ∈ T.schema p.left ∩ T.schema p.right,
      extendRow _ x j = extendRow _ y j

theorem check_iff {n u g} (fit : (T.layout m).Fits n u g) :
    p.check u = true ↔ p.valid g := by
  simp only [check,decide_eq_true_eq,T.matrix_agreement g p.left fit p.right p.a p.b p.ha p.hb,
    card_eq_zero,eq_empty_iff_forall_notMem,mem_filter,mem_product,valid]
  constructor
  · intro h x hx y hy e
    exact h (x,y) ⟨⟨hx,hy⟩,e⟩
  · rintro h ⟨x,y⟩ ⟨⟨hx,hy⟩,e⟩
    exact h x hx y hy e

end ForbiddenPair

theorem count_forbidden [NeZero K] (ps : List (T.ForbiddenPair (m := m)))
    (v : ↥(menuQueries (fun b : Accepted
      (fun n u => (T.scheme m).check n u && ps.all (fun p => p.check u))
      (groupBudget m K) => sizes b.val)) → ℕ) (hv : ∀ q, v q = a q.val) :
    (T.layout m).countMenu (fun b : Accepted
      (fun n u => (T.scheme m).check n u && ps.all (fun p => p.check u))
      (groupBudget m K) => sizes b.val) (fun b => target b.val) v =
      Nat.card {g : (T.layout m).Assignment // ∀ p ∈ ps, p.valid g} := by
  rw [T.count_unbounded (fun _ u => ps.all (fun p => p.check u)) v hv]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro g
  constructor
  · rintro ⟨n,u,h,fit⟩ p hp
    exact (p.check_iff fit).mp ((List.all_eq_true.mp h) p hp)
  · intro h
    obtain ⟨n,u,fit⟩ := T.exists_fits g
    exact ⟨n,u,List.all_eq_true.mpr (fun p hp => (p.check_iff fit).mpr (h p hp)),fit⟩

end GraphCounts.Decode.Row.Tables
