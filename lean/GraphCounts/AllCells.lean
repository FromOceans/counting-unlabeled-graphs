import GraphCounts.MixedFilter

/-! Finite enumeration of the joint histogram. The index type depends only
on the vertex bound and the supplied marks, not on the cycle count. -/
namespace GraphCounts.Mark.Joint
open Finset Decode

abbrev Index (L : List ℕ) (n : ℕ) :=
  Fin (n.choose 2 + 1) × ((d : ↥L.toFinset) → Fin (n+1) × Fin (d.val*n+1))

variable {L : List ℕ} {n c : ℕ}

def multiplicities (x : Index L n) (d : ℕ) :=
  if h : d ∈ L.toFinset then (x.2 ⟨d,h⟩).1.val else 0

def sums (x : Index L n) (d : ℕ) :=
  if h : d ∈ L.toFinset then (x.2 ⟨d,h⟩).2.val else 0

def full (L : List ℕ) (n c : ℕ) : Selection (Index L n) L c where
  cells := univ.filter fun x => sums x 1 = c ∧
    ∀ d ∈ L, 0 < d ∧ multiplicities x d ≤ c ∧ sums x d ≤ d*c
  mult := multiplicities
  gcdSum := sums
  orbit := fun x => x.1.val
  unitSum := fun _ h => (mem_filter.mp h).2.1
  valid := fun _ h => (mem_filter.mp h).2.2
  unique := by
    intro x _ y _ ho h
    apply Prod.ext (Fin.ext ho)
    funext d
    have hh := h d.val (List.mem_toFinset.mp d.property)
    simp only [multiplicities,sums,dif_pos d.property] at hh
    exact Prod.ext (Fin.ext hh.1) (Fin.ext hh.2)

theorem F_one (M : List ℕ) : F 1 M = M.length := by
  induction M with
  | nil => rfl
  | cons x M ih =>
    change Nat.gcd 1 x + F 1 M = _
    simp [ih,add_comm]

theorem full_iff (h1 : 1 ∈ L) (pos : ∀ d ∈ L, 0 < d) (p : PermN n) :
    p ∈ (full L n c).accepted n ↔ cycles p = c := by
  classical
  simp only [Selection.accepted,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨x,_,hx⟩
    exact hx.1
  · intro hc
    let M := (shape p).parts
    have hm : M.card = c := (shape_cycles p).symm.trans hc
    have hl : M.toList.length = c := by rw [Multiset.length_toList,hm]
    have hn : c ≤ n := hc ▸ cycles_le p
    have hF (d) (hd : d ∈ L) : F d M.toList ≤ d*c := by
      rw [← hl]
      exact (F_bounds d _ (pos d hd) (fun _ hx =>
        (shape p).parts_pos (Multiset.mem_toList.mp hx))).1
    have hcount (d) : M.count d ≤ c := (Multiset.count_le_card d M).trans_eq hm
    let x : Index L n := ⟨⟨E p,Nat.lt_succ_of_le (orbit_bound p)⟩,fun d =>
      (⟨M.count d.val,Nat.lt_succ_of_le ((hcount _).trans hn)⟩,
       ⟨F d.val M.toList,Nat.lt_succ_of_le ((hF _ (List.mem_toFinset.mp d.property)).trans
         (Nat.mul_le_mul_left _ hn))⟩)⟩
    have hm' (d) (hd : d ∈ L) : multiplicities x d = M.count d := by
      rw [multiplicities,dif_pos (List.mem_toFinset.mpr hd)]
    have hf' (d) (hd : d ∈ L) : sums x d = F d M.toList := by
      rw [sums,dif_pos (List.mem_toFinset.mpr hd)]
    refine ⟨x,mem_filter.mpr ⟨mem_univ _,?_,?_⟩,hc,?_,rfl⟩
    · exact (hf' 1 h1).trans ((F_one _).trans hl)
    · intro d hd
      exact ⟨pos d hd,(hm' d hd).trans_le (hcount _),(hf' d hd).trans_le (hF _ hd)⟩
    · simp only [test,List.all_eq_true,decide_eq_true_eq]
      exact fun d hd => ⟨(hm' d hd).symm,(hf' d hd).symm⟩

end GraphCounts.Mark.Joint

namespace GraphCounts.Decode.Target
open Finset Mark.Joint
variable {k B r : ℕ} {p : ℕ → ℕ} {n : Fin k → ℕ} {marks : List ℕ}
variable (u : Target k)

def countMerged (p : ℕ → ℕ) (is : List (Fin k)) (N : ℕ) (marks : List ℕ)
    (v : ↥(allQueries marks N (2*(N*N)+1)) → ℕ) :=
  readAll N (2*(N*N)+1) (fun j => u.select p is (full marks N j.val)) v

open scoped Classical in
noncomputable def mergedClass (p : ℕ → ℕ) (is : List (Fin k)) (n : Fin k → ℕ) :=
  (univ : Finset (PermN (mergedSize p n is))).filter fun q =>
    ∃ L : Fin k → List ℕ, GroupTags p L ∧ (∀ i, (L i).sum = n i) ∧
      (combined p L is).Perm (shape q).parts.toList ∧ u.realizes L

theorem countMerged_correct (pr : ∀ i ∈ range k, (p i).Prime)
    (inj : Set.InjOn p ↑(range k)) (is : List (Fin k)) (hn : is.Nodup)
    (ha : ∀ i, i ∈ is) (large : ∀ i : Fin k, (is.map n).sum < p i)
    (hw : TagWindow p k B (2*r^2)) (bound : ∀ i, n i ≤ r)
    (nd : marks.Nodup) (pos : ∀ d ∈ marks, 0 < d) (h1 : 1 ∈ marks) (h2 : 2 ∈ marks)
    (hp : ∀ i : Fin k, p i ∈ marks) (hd : ∀ i : Fin k, groupScale p i ∈ marks)
    (v : ↥(allQueries marks (mergedSize p n is)
      (2*(mergedSize p n is * mergedSize p n is)+1)) → ℕ) (hv : ∀ i, v i = a i.val) :
    u.countMerged p is (mergedSize p n is) marks v = (u.mergedClass p is n).card := by
  classical
  obtain ⟨ht,hb⟩ := concrete_radix (mergedSize p n is)
  rw [countMerged,readAll_correct ht hb nd h1 h2 _ v hv]
  apply congrArg Finset.card
  ext q
  simp only [mem_biUnion,mem_univ,true_and,mergedClass,mem_filter]
  constructor
  · rintro ⟨j,hj⟩
    exact ((u.selected_iff pr inj is hn ha large hw bound h2 hp hd _ q).mp hj).2
  · intro h
    let j : Fin (mergedSize p n is + 1) := ⟨GraphCounts.cycles q,Nat.lt_succ_of_le (cycles_le q)⟩
    exact ⟨j,(u.selected_iff pr inj is hn ha large hw bound h2 hp hd _ q).mpr
      ⟨(full_iff h1 pos q).mpr rfl,h⟩⟩

end GraphCounts.Decode.Target
