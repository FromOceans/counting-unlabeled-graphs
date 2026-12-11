import GraphCounts.LayoutFilter

/-! Completeness of the numerical filter for schemes with exact row universes,
the designated prefix groups and capacity for every cell in each block. -/
namespace GraphCounts.Decode.Row.Scheme
open Finset Mark
variable {k t m r : ℕ} {d : Layout k t} (s : Scheme d m r)

structure Ready : Prop where
  codes : ∀ j, ∀ a ∈ d.rows j, ∃ x, a = code (labelAt s.hm) (s.schema j) x
  endpoints : ∀ j, ∀ a ∈ s.schema j,
    s.left a ∈ d.groups none ∧ s.right a ∈ d.groups none ∧
    s.cut (s.left a) = (searchBand r m a).1 ∧ s.cut (s.right a) = (searchBand r m a).2
  capacity : ∀ j, radius m (d.rows j).card (s.schema j).card ≤ r
  width : ∀ j, 2*((s.schema j).card+1)*((d.rows j).card*(d.rows j).card+1) ≤ denominator r

variable [NeZero m] {n : Fin k → ℕ} {u : Target k} {R : Fin k → Shape}

theorem complete (ready : s.Ready) (hR : R ∈ u.families n) (hv : d.Valid R) :
    s.check n u = true := by
  classical
  have hu := ((u.family_iff R).mp hR).2
  have aux (i) (hi : i ∈ d.groups none) : prefixTest n u i (s.cut i) = true := by
    apply (prefix_iff n u hR i _).mpr
    apply Multiset.coe_eq_coe.mp
    rw [lists,Multiset.coe_toList,hv.1 i hi,s.auxiliary i hi,Finset.coe_toList]
  simp only [check,checkBlock,decide_eq_true_eq]
  refine ⟨aux,?_⟩
  intro j
  let C := d.groups (some j)
  let S := s.schema j
  obtain ⟨nd,disj,cover⟩ := hv.2 j
  have total : ∑ i ∈ C, u.cycles i = (d.rows j).card := by
    rw [← cover,card_biUnion disj]
    apply sum_congr rfl
    intro i hi
    rw [Multiset.toFinset_card_of_nodup (nd i hi)]
    simpa [lists] using (hu.1 i).symm
  have bound (i) (hi : i ∈ C) : u.cycles i ≤ (d.rows j).card :=
    (single_le_sum (f := u.cycles) (fun _ _ => Nat.zero_le _) hi).trans total.le
  have pref (a) (ha : a ∈ S) :
      prefixTest n u (s.left a) (searchBand r m a).1 = true ∧
      prefixTest n u (s.right a) (searchBand r m a).2 = true := by
    obtain ⟨hl,hr,el,er⟩ := ready.endpoints j a ha
    rw [← el,← er]
    exact ⟨aux _ hl,aux _ hr⟩
  have enc (i) (hi : i ∈ C) : ∃ x : Fin (lists R i).length → ℕ → Fin m,
      ∀ z, (lists R i).get z = code (labelAt s.hm) S (x z) := by
    refine Classical.axiomOfChoice (r := fun z x => (lists R i).get z = code (labelAt s.hm) S x) ?_
    intro z
    apply ready.codes j
    rw [← cover]
    exact mem_biUnion.mpr ⟨i,hi,Multiset.mem_toFinset.mpr
      (Multiset.mem_toList.mp (List.get_mem (lists R i) z))⟩
  refine ⟨pref,?_,total,?_⟩
  · intro i hi
    have hr : radius m (u.cycles i) S.card ≤ r := by
      apply le_trans _ (ready.capacity j)
      unfold radius
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.add_le_add_right (bound i hi) 1)) _
    exact ⟨hr,(rowTest_iff n u hR S i s.left s.right hr
      (fun a ha => (pref a ha).1) (fun a ha => (pref a ha).2)).mpr (enc i hi)⟩
  · intro i hi l hl
    have hw := (Nat.mul_le_mul_left (2*(S.card+1)) (Nat.add_le_add_right
      (Nat.mul_le_mul (bound i hi) (bound l hl)) 1)).trans (ready.width j)
    refine ⟨hw,?_⟩
    let I := fun a => (univ : Finset (Fin (lists R a).length))
    have hc (a) : (I a).card = u.cycles a :=
      (card_univ.trans (Fintype.card_fin _)).trans (hu.1 a)
    have repr (a) (ha : a ∈ C) : ∃ x : Fin (lists R a).length → ℕ → Fin m,
        (encoded (labelAt s.hm) S (I a) x).Perm (lists R a) := by
      obtain ⟨x,hx⟩ := enc a ha
      refine ⟨x,?_⟩
      unfold encoded
      rw [← funext hx]
      exact indexed_perm _
    obtain ⟨x,hx⟩ := repr i hi
    rw [← hc i,← hc l] at hw
    split
    · next e =>
        subst l
        have h := self_iff (label_narrow s.hm) (label_prime s.hm) (label_injective s.hm)
          S (I i) x hw
        rw [gcd_perm hx,G_symm,gcd_perm hx,hu.2.2,hc] at h
        apply h.mp
        apply hx.nodup_iff.mpr
        apply Multiset.coe_nodup.mp
        rw [lists,Multiset.coe_toList]
        exact nd i hi
    · next ne =>
        obtain ⟨y,hy⟩ := repr l hl
        have h := disjoint_iff (label_narrow s.hm) S (I i) (I l) x y
          (label_prime s.hm) (label_injective s.hm) hw
        rw [gcd_perm hx,G_symm,gcd_perm hy,G_symm,hu.2.2] at h
        apply h.mp
        apply disjoint_left.mpr
        intro a ha hb
        exact disjoint_left.mp (disj hi hl ne)
          (by simpa [lists] using hx.mem_iff.mp (List.mem_toFinset.mp ha))
          (by simpa [lists] using hy.mem_iff.mp (List.mem_toFinset.mp hb))

theorem check_iff (ready : s.Ready) (hR : R ∈ u.families n) :
    s.check n u = true ↔ d.Valid R :=
  ⟨fun h => s.valid h R hR,s.complete ready hR⟩

omit [NeZero m] in
theorem encode_valid (g : d.Assignment) : d.Valid (d.encode g) := by
  constructor
  · intro i hi
    unfold Layout.encode
    rw [(mem_filter.mp hi).2]
  intro j
  have mem (i) (hi : i ∈ d.groups (some j)) (a : ℕ) :
      a ∈ (d.encode g i).toFinset ↔
        ∃ h : a ∈ d.rows j, (g j ⟨a,h⟩).val = i := by
    unfold Layout.encode
    rw [(mem_filter.mp hi).2]
    simp only [Finset.val_toFinset,mem_filter]
    exact ⟨fun h => h.2,fun h => ⟨h.choose,h⟩⟩
  refine ⟨?_,?_,?_⟩
  · intro i hi
    unfold Layout.encode
    rw [(mem_filter.mp hi).2]
    exact Finset.nodup _
  · intro i hi l hl ne
    apply disjoint_left.mpr
    intro a ha hb
    obtain ⟨_,e⟩ := (mem i hi a).mp ha
    obtain ⟨_,f⟩ := (mem l hl a).mp hb
    exact ne (e.symm.trans f)
  · ext a
    constructor
    · intro ha
      obtain ⟨i,hi,h⟩ := mem_biUnion.mp ha
      exact ((mem i hi a).mp h).choose
    · intro ha
      let i := g j ⟨a,ha⟩
      exact mem_biUnion.mpr ⟨i.val,i.property,(mem _ i.property a).mpr ⟨ha,rfl⟩⟩

theorem count_filtered (ready : s.Ready) (bound : ℕ)
    (extra : (Fin k → ℕ) → Target k → Bool)
    (v : ↥(menuQueries (fun b : Accepted (fun n u => s.check n u && extra n u) bound =>
      sizes b.val)) → ℕ) (hv : ∀ q, v q = a q.val) :
    d.countMenu (fun b : Accepted (fun n u => s.check n u && extra n u) bound =>
      sizes b.val) (fun b => target b.val) v =
      Nat.card {g : d.Assignment // ∃ n u, (∀ i, n i ≤ bound) ∧
        extra n u = true ∧ d.Fits n u g} := by
  rw [s.count_checked bound extra v hv]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro g
  constructor
  · rintro ⟨n,u,hb,h,hg⟩
    exact ⟨n,u,hb,(Bool.and_eq_true_iff.mp h).2,hg⟩
  · rintro ⟨n,u,hb,h,hg⟩
    have hc := s.complete ready ((u.family_iff (n := n) (d.encode g)).mpr hg) (encode_valid g)
    exact ⟨n,u,hb,Bool.and_eq_true_iff.mpr ⟨hc,h⟩,hg⟩

end GraphCounts.Decode.Row.Scheme
