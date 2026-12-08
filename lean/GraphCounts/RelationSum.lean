import GraphCounts.Relations

/-! Sum the bounded targets for simultaneous relations using sorted auxiliary shapes. -/
namespace GraphCounts.Decode.Row.Layout
open Finset Mark
variable {k t : ℕ} {ι : Type} [Fintype ι] (d : Layout k t)
variable (n : ι → Fin k → ℕ) (u : ι → Target k)

def correction : Option (Fin t) → ℕ
  | none => ∏ i ∈ d.groups none, z ((d.aux i).sort (· ≤ ·))
  | some j => ∏ x ∈ d.rows j, x

theorem correction_eq : d.correction = d.weight := by
  funext j
  cases j with
  | some j => rfl
  | none =>
    apply prod_congr rfl
    intro i _
    apply z_perm
    apply Multiset.coe_eq_coe.mp
    simp [lists]

theorem matches_unique {a b : Fin k → ℕ} {s t : Target k} {g : d.Assignment}
    (hs : d.Fits a s g) (ht : d.Fits b t g) : a = b ∧ s = t := by
  have he : a = b := funext fun i => (hs.1 i).2.symm.trans (ht.1 i).2
  have hc : s.cycles = t.cycles := funext fun i => (hs.2.1 i).symm.trans (ht.2.1 i)
  have hf : s.fixed = t.fixed := funext fun i => (hs.2.2.1 i).symm.trans (ht.2.2.1 i)
  have hm : s.matrix = t.matrix := funext fun i => funext fun j =>
    (hs.2.2.2 i j).symm.trans (ht.2.2.2 i j)
  exact ⟨he,by cases s; cases t; simp_all⟩

def countMenu (v : ↥(menuQueries n) → ℕ) :=
  ∑ i, (u i).recoverFamilies (n i) (∏ j, d.correction j) (restrictAnswers n v i)

theorem countMenu_correct
    (distinct : Function.Injective (fun i => (n i,u i)))
    (cover : ∀ i, ∀ R ∈ (u i).families (n i), d.Valid R)
    (v : ↥(menuQueries n) → ℕ) (hv : ∀ q, v q = a q.val) :
    d.countMenu n u v =
      Nat.card {g : d.Assignment // ∃ i, d.Fits (n i) (u i) g} := by
  classical
  let cells := fun i => (univ : Finset (d.Assignment)).filter (d.Fits (n i) (u i))
  have disj : (↑(univ : Finset ι) : Set ι).PairwiseDisjoint cells := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro g hi hj
    obtain ⟨e,f⟩ := d.matches_unique (mem_filter.mp hi).2 (mem_filter.mp hj).2
    exact ne (distinct (Prod.ext e f))
  have eq : (univ : Finset (d.Assignment)).filter
      (fun g => ∃ i, d.Fits (n i) (u i) g) = univ.biUnion cells := by
    ext g
    simp [cells]
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,eq,card_biUnion disj]
  apply sum_congr rfl
  intro i _
  have h : ∀ q, restrictAnswers n v i q = a q.val := fun q => hv ⟨q.val,
    mem_biUnion.mpr ⟨i,mem_univ _,q.property⟩⟩
  rw [d.correction_eq,d.count_relations (n i) (u i) (cover i) _ h,
    Nat.card_eq_fintype_card,Fintype.card_subtype]

variable (accept : (Fin k → ℕ) → Target k → Bool)

theorem accepted_iff (r : ℕ) (g : d.Assignment) :
    (∃ b : Accepted accept r, d.Fits (sizes b.val) (target b.val) g) ↔
      ∃ n u, (∀ i, n i ≤ r) ∧ accept n u = true ∧ d.Fits n u g := by
  constructor
  · rintro ⟨b,h⟩
    exact ⟨_,_,fun i => Nat.le_of_lt_succ (b.val.val.1 i).isLt,b.property,h⟩
  · rintro ⟨n,u,hn,ha,h⟩
    obtain ⟨b,rfl,rfl⟩ := box_complete n u hn (d.encode g)
      ((u.family_iff _).mpr h)
    exact ⟨⟨b,ha⟩,h⟩

theorem count_box (r : ℕ)
    (cover : ∀ b : Accepted accept r, ∀ R ∈ (target b.val).families (sizes b.val),
      d.Valid R)
    (v : ↥(menuQueries (fun b : Accepted accept r => sizes b.val)) → ℕ)
    (hv : ∀ q, v q = a q.val) :
    d.countMenu (fun b : Accepted accept r => sizes b.val) (fun b => target b.val) v =
      Nat.card {g : d.Assignment // ∃ n u, (∀ i, n i ≤ r) ∧
        accept n u = true ∧ d.Fits n u g} := by
  rw [d.countMenu_correct _ _ (fun _ _ e => Subtype.ext (box_injective e)) cover v hv]
  exact Nat.card_congr (Equiv.subtypeEquivRight (d.accepted_iff accept r))

theorem box_size {r : ℕ} (b : Box k r) : totalSize (sizes b) ≤ k*r := by
  have h (l : List (Fin k)) : (l.map (sizes b)).sum ≤ l.length*r := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      have hi : sizes b i ≤ r := Nat.le_of_lt_succ (b.val.1 i).isLt
      omega
  simpa [totalSize,indices] using h (indices k)

theorem box_queries (r : ℕ) :
    (menuQueries (fun b : Accepted accept r => sizes b.val)).card ≤
      tupleBound k (k*r) + 1 :=
  menu_card _ (fun b => box_size b.val)

end GraphCounts.Decode.Row.Layout
