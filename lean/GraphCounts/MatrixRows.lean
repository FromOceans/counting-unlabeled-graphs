import GraphCounts.RelationSum

/-! Numerical tests for prime prefixes and relation cells in a joint target. -/
namespace GraphCounts.Decode.Row
open Finset Mark
variable {k : ℕ} (n : Fin k → ℕ) (u : Target k)

def prefixTest (i : Fin k) (cut : ℕ) : Bool :=
  decide (u.fixed i = 0 ∧ u.cycles i = (initialPrimes cut).card ∧
    n i = ∑ x ∈ initialPrimes cut, x ∧
    u.matrix i i = n i + u.cycles i * (u.cycles i - 1))

variable {R : Fin k → Shape} (hR : R ∈ u.families n)
include hR

theorem prefix_iff (i : Fin k) (cut : ℕ) :
    prefixTest n u i cut = true ↔ (lists R i).Perm (initialPrimes cut).toList := by
  obtain ⟨hv,hu⟩ := (u.family_iff R).mp hR
  have pos : ∀ x ∈ lists R i, 0 < x :=
    fun x hx => (hv i).1 x (Multiset.mem_toList.mp hx)
  have hs : (lists R i).sum = n i := by simp [lists,(hv i).2]
  simp only [prefixTest,decide_eq_true_eq,← hu.2.1 i,← hu.1 i,← hs,← hu.2.2 i i,
    List.count_eq_zero]
  constructor
  · rintro ⟨nf,len,mass,score⟩
    exact force_prefix cut _ pos nf len mass score
  · intro perm
    have prime (x) (hx : x ∈ lists R i) : x.Prime :=
      (mem_filter.mp (mem_toList.mp (perm.mem_iff.mp hx))).2
    have nd := perm.nodup_iff.mpr (nodup_toList _)
    refine ⟨fun h => Nat.not_prime_one (prime 1 h),by simpa using perm.length_eq,
      perm.sum_eq.trans (sum_toList _), (G_minimum _ pos).2.mpr ?_⟩
    exact List.Pairwise.imp_of_mem (fun hx hy ne =>
      (Nat.coprime_primes (prime _ hx) (prime _ hy)).mpr ne) nd

omit hR in
theorem indexed_perm (L : List ℕ) :
    ((univ : Finset (Fin L.length)).toList.map L.get).Perm L := by
  have h : (univ : Finset (Fin L.length)).toList.Perm (List.finRange L.length) :=
    (List.perm_ext_iff_of_nodup (nodup_toList _) (List.nodup_finRange _)).mpr
      (by intro a; simp)
  simpa only [← List.ofFn_eq_map,List.ofFn_get] using h.map L.get

def matrixScore (u : Target k) (m : ℕ) (i a b : Fin k) :=
  u.matrix b i - u.matrix a i - m*u.cycles i

theorem matrix_score {m r : ℕ} (hm : m ≤ r) (i a b : Fin k) (j : ℕ)
    (ha : prefixTest n u a (searchBand r m j).1 = true)
    (hb : prefixTest n u b (searchBand r m j).2 = true) :
    measured (labelAt hm) univ (lists R i).get j = matrixScore u m i a b := by
  have hu := ((u.family_iff R).mp hR).2
  rw [computed_score hm j _ _ _ _ ((prefix_iff n u hR a _).mp ha)
    ((prefix_iff n u hR b _).mp hb),card_univ,Fintype.card_fin]
  have eq (q : Fin k) :
      G (lists R q) (univ.toList.map (lists R i).get) = u.matrix q i := by
    rw [G_symm,gcd_perm (indexed_perm _),G_symm,hu.2.2]
  rw [eq,eq,matrixScore,hu.1 i]

def rowTest (m r : ℕ) (S : Finset ℕ) (i : Fin k) (a b : ℕ → Fin k) : Bool :=
  decide (n i < (u.cycles i+1)*floorProduct (fun j => (searchBand r m j).1) S ∧
    ∀ j ∈ S, u.cycles i * ((searchBand r m j).1 - 1) ≤ matrixScore u m i (a j) (b j) ∧
      matrixScore u m i (a j) (b j) ≤ u.cycles i * ((searchBand r m j).2 - 1))

theorem rowTest_iff {m r : ℕ} [NeZero m] (S : Finset ℕ) (i : Fin k)
    (a b : ℕ → Fin k) (hr : radius m (u.cycles i) S.card ≤ r)
    (ha : ∀ j ∈ S, prefixTest n u (a j) (searchBand r m j).1 = true)
    (hb : ∀ j ∈ S, prefixTest n u (b j) (searchBand r m j).2 = true) :
    rowTest n u m r S i a b = true ↔
      ∃ x : Fin (lists R i).length → ℕ → Fin m, ∀ z,
        (lists R i).get z = code (labelAt ((radius_ge _ _ _).trans hr)) S (x z) := by
  obtain ⟨hv,hu⟩ := (u.family_iff R).mp hR
  let L := lists R i
  have hc : (univ : Finset (Fin L.length)).card = u.cycles i :=
    (card_univ.trans (Fintype.card_fin _)).trans (hu.1 i)
  have hs : ∑ z, L.get z = n i := by
    rw [← List.sum_ofFn,List.ofFn_get]
    simp [L,lists,(hv i).2]
  have hp : ∀ z ∈ (univ : Finset (Fin L.length)), 0 < L.get z :=
    fun z _ => (hv i).1 _ (Multiset.mem_toList.mp (List.get_mem L z))
  have h := computed_rows_iff m univ S L.get hp (r := r) (by rw [hc]; exact hr)
  simp only [mem_univ,forall_const] at h
  apply Iff.trans _ h
  simp only [rowTest,decide_eq_true_eq,hs,hc]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro j
  apply forall_congr'
  intro hj
  rw [matrix_score n u hR _ i (a j) (b j) j (ha j hj) (hb j hj)]

end GraphCounts.Decode.Row
