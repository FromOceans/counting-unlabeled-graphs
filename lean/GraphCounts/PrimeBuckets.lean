import GraphCounts.PrimePrefix

/-! Extract exactly m consecutive primes from a finite density bound. -/
namespace GraphCounts.Decode
open Finset

def primeBand (a b : ℕ) := initialPrimes b \ initialPrimes a

theorem mem_band {a b x : ℕ} :
    x ∈ primeBand a b ↔ a ≤ x ∧ x < b ∧ x.Prime := by
  simp only [primeBand,initialPrimes,mem_sdiff,mem_filter,mem_range]
  by_cases hp : x.Prime <;> simp [hp]; omega

theorem band_split {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    (primeBand a c).card = (primeBand a b).card + (primeBand b c).card := by
  have h : primeBand a c = primeBand a b ∪ primeBand b c := by
    ext x
    simp only [mem_union,mem_band]
    by_cases hp : x.Prime <;> simp [hp]; omega
  rw [h,card_union_of_disjoint]
  exact disjoint_left.mpr fun _ hx hy =>
    (not_lt_of_ge (mem_band.mp hy).1) (mem_band.mp hx).2.1

theorem band_trim (a m d : ℕ) (h : m ≤ (primeBand a (a+d)).card) :
    ∃ b, a ≤ b ∧ b ≤ a+d ∧ (primeBand a b).card = m := by
  induction d with
  | zero =>
    simp [primeBand] at h
    exact ⟨a,le_rfl,le_rfl,by simp [primeBand,h]⟩
  | succ d ih =>
    by_cases hm : m ≤ (primeBand a (a+d)).card
    · obtain ⟨b,hb,hu,e⟩ := ih hm
      exact ⟨b,hb,by omega,e⟩
    have hs : primeBand (a+d) (a+(d+1)) ⊆ {a+d} := by
      intro x hx
      rw [mem_singleton]
      have := mem_band.mp hx
      omega
    have hc := card_le_card hs
    rw [card_singleton] at hc
    have e := band_split (a := a) (b := a+d) (c := a+(d+1)) (by omega) (by omega)
    exact ⟨_,by omega,le_rfl,by omega⟩

theorem dense_bucket (a w m D : ℕ)
    (h : D*m < (primeBand a (a+D*w)).card) :
    ∃ l, a ≤ l ∧ l+w ≤ a+D*w ∧ m ≤ (primeBand l (l+w)).card := by
  induction D with
  | zero => simp [primeBand] at h
  | succ D ih =>
    rw [Nat.succ_mul,Nat.succ_mul,← add_assoc] at h
    rw [Nat.succ_mul,← add_assoc]
    rw [band_split (b := a+D*w) (by omega) (by omega)] at h
    by_cases hm : m ≤ (primeBand (a+D*w) (a+D*w+w)).card
    · exact ⟨_,by omega,le_rfl,hm⟩
    obtain ⟨l,hl,hu,e⟩ := ih (by omega)
    exact ⟨l,hl,by omega,e⟩

theorem narrow_band {X D m : ℕ} (hd : 0 < D)
    (density : D*m < (primeBand X (X+D*(X/D))).card) :
    ∃ l r, X ≤ l ∧ l ≤ r ∧ r ≤ 2*X ∧ D*r ≤ (D+1)*l ∧ (primeBand l r).card = m := by
  obtain ⟨l,hl,hu,hc⟩ := dense_bucket X (X/D) m D density
  obtain ⟨r,hr,he,hm⟩ := band_trim l m _ hc
  have hdv := Nat.mul_div_le X D
  have hw := Nat.le_mul_of_pos_left (X/D) hd
  refine ⟨l,r,hl,hr,by omega,?_,hm⟩
  have h := Nat.mul_le_mul_left D he
  rw [Nat.mul_add] at h
  rw [Nat.add_mul,one_mul]
  omega

theorem band_prefix {l r : ℕ} (h : l ≤ r) :
    (initialPrimes r).toList.Perm ((initialPrimes l).toList ++ (primeBand l r).toList) := by
  have hd : List.Disjoint (initialPrimes l).toList (primeBand l r).toList := by
    intro x hx hy
    exact (mem_sdiff.mp (mem_toList.mp hy)).2 (mem_toList.mp hx)
  apply (List.perm_ext_iff_of_nodup (nodup_toList _)
    (List.nodup_append.mpr ⟨nodup_toList _,nodup_toList _,fun a ha b hb e => hd ha (e.symm ▸ hb)⟩)).mpr
  intro x
  simp only [List.mem_append,mem_toList,mem_band,initialPrimes,mem_filter,mem_range]
  by_cases hp : x.Prime <;> simp [hp]; omega

theorem band_score {l r : ℕ} (h : l ≤ r) (L A B : List ℕ)
    (ha : A.Perm (initialPrimes l).toList) (hb : B.Perm (initialPrimes r).toList) :
    G B L - G A L = G (primeBand l r).toList L := by
  rw [gcd_perm (hb.trans (band_prefix h)),G_append,gcd_perm ha,Nat.add_sub_cancel_left]

end GraphCounts.Decode
