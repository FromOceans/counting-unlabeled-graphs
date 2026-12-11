import GraphCounts.LinkTables

/-! Recognize the graph of a permutation by the diagonal gcd statistic. -/
namespace GraphCounts.Tableau
open Finset Decode
variable {m : ℕ} (p : ℕ × Fin m → ℕ) (pr : ∀ z, (p z).Prime)
    (inj : Function.Injective p) {i j : ℕ} (ne : i ≠ j)

def pairCode (i j : ℕ) (z : Fin m × Fin m) := p (i,z.1) * p (j,z.2)

include pr inj ne in
theorem pair_coprime (a b : Fin m × Fin m) :
    Nat.Coprime (pairCode p i j a) (pairCode p i j b) ↔ a.1 ≠ b.1 ∧ a.2 ≠ b.2 := by
  have hp (x y : ℕ × Fin m) : Nat.Coprime (p x) (p y) ↔ x ≠ y := by
    rw [Nat.coprime_primes (pr x) (pr y),inj.ne_iff]
  simp [pairCode,Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_right,hp,ne,Ne.symm ne]

theorem both_projections (l : List (Fin m × Fin m)) :
    l.Pairwise (fun a b => a.1 ≠ b.1 ∧ a.2 ≠ b.2) ↔
      (l.map Prod.fst).Nodup ∧ (l.map Prod.snd).Nodup := by
  simp only [List.Nodup,List.pairwise_map,List.pairwise_and_iff]

noncomputable def pairList (i j : ℕ) (s : Binary m) := s.toList.map (pairCode p i j)

include pr inj ne in
theorem matching_score (s : Binary m) :
    let L := pairList p i j s
    Matching s ↔ L.length = m ∧ G L L = L.sum + L.length*(L.length-1) := by
  let L := pairList p i j s
  have pos (x) (hx : x ∈ L) : 0 < x := by
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    exact Nat.mul_pos (pr _).pos (pr _).pos
  change Matching s ↔ L.length = m ∧ _
  rw [(G_minimum L pos).2]
  change Matching s ↔ (s.toList.map _).length = m ∧ (s.toList.map _).Pairwise _
  simp only [List.length_map,length_toList,List.pairwise_map,pair_coprime p pr inj ne,
    both_projections,List.nodup_map_iff_inj_on s.nodup_toList,mem_toList]
  unfold Matching Set.InjOn
  constructor
  · rintro ⟨h,f,g⟩
    exact ⟨h,fun _ ha _ hb => f ha hb,fun _ ha _ hb => g ha hb⟩
  · rintro ⟨h,f,g⟩
    exact ⟨h,fun {_} ha {_} hb => f _ ha _ hb,fun {_} ha {_} hb => g _ ha _ hb⟩

include pr inj ne in
theorem score_iff_unique (s : Binary m) :
    let L := pairList p i j s
    (L.length = m ∧ G L L = L.sum + L.length*(L.length-1)) ↔
      ∃! f : PermN m, s = graphOf f :=
  (matching_score p pr inj ne s).symm.trans (matching_iff s)

/- Actual codes on the binary schema use exactly the two prime factors. -/
include ne in
theorem pairCode_eq (x : ℕ → Fin m) :
    Row.code p {i,j} x = pairCode p i j (x i,x j) := by
  simp [Row.code,pairCode,ne]

/- Apply the diagonal test to one realized target group. -/
include pr inj ne in
theorem target_link_iff {k : ℕ} {n : Fin k → ℕ} {u : Target k}
    {R : Fin k → Mark.Shape} (hR : R ∈ u.families n) (a : Fin k) (s : Binary m)
    (repr : (lists R a).Perm (pairList p i j s)) :
    (u.cycles a = m ∧ u.matrix a a = n a + u.cycles a*(u.cycles a-1)) ↔
      ∃! f : PermN m, s = graphOf f := by
  obtain ⟨hv,hu⟩ := (u.family_iff R).mp hR
  have hc := repr.length_eq.symm.trans (hu.1 a)
  have hs : (pairList p i j s).sum = n a := by
    rw [← repr.sum_eq]
    simp [lists,(hv a).2]
  have he : G (pairList p i j s) (pairList p i j s) = u.matrix a a := by
    rw [gcd_perm repr.symm,G_symm,gcd_perm repr.symm,hu.2.2]
  simpa only [hc,hs,he] using score_iff_unique p pr inj ne s

end GraphCounts.Tableau
