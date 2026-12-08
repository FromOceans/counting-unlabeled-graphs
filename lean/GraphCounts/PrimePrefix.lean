import GraphCounts.RowComplete

/-! Self-scores force coprimality. Differences of prefix scores recover
the segment statistics used by the row tests. -/
namespace GraphCounts.Decode
open Finset Mark

theorem F_minimum (x : ℕ) (hx : 0 < x) (L : List ℕ) :
    L.length ≤ F x L ∧ (F x L = L.length ↔ ∀ y ∈ L, Nat.Coprime x y) := by
  induction L with
  | nil => simp [F]
  | cons y L ih =>
    have h := Nat.gcd_pos_of_pos_left y hx
    have e : F x (y::L) = Nat.gcd x y + F x L := rfl
    rw [e,List.length_cons,List.forall_mem_cons,← ih.2,Nat.Coprime]
    omega

theorem G_minimum (L : List ℕ) (pos : ∀ x ∈ L, 0 < x) :
    L.sum + L.length*(L.length-1) ≤ G L L ∧
    (G L L = L.sum + L.length*(L.length-1) ↔ L.Pairwise Nat.Coprime) := by
  induction L with
  | nil => simp [G]
  | cons x L ih =>
    obtain ⟨hx,hl⟩ := List.forall_mem_cons.mp pos
    obtain ⟨h1,h2⟩ := ih hl
    obtain ⟨h3,h4⟩ := F_minimum x hx L
    have e : G (x::L) L = F x L + G L L := rfl
    have f : F x (x::L) = x + F x L := by simp [F]
    have ar : (L.length+1)*L.length = L.length*(L.length-1)+2*L.length := by
      cases L.length with
      | zero => simp
      | succ n => simp only [Nat.add_sub_cancel]; ring
    rw [G_cons,f,e,List.sum_cons,List.length_cons,Nat.add_sub_cancel,ar,
      List.pairwise_cons,← h2,← h4]
    omega

theorem gcd_perm {A B : List ℕ} (h : A.Perm B) (C : List ℕ) :
    G A C = G B C := (h.map (fun x => F x C)).sum_eq

namespace Row
variable {α β : Type} [Fintype α]

theorem measured_prefix (p : ℕ × α → ℕ) (L : Finset β) (size : β → ℕ)
    (j : ℕ) (small large : List ℕ)
    (h : large.Perm (small ++ univ.toList.map (segment p j))) :
    measured p L size j =
      G large (L.toList.map size) - G small (L.toList.map size) - Fintype.card α * L.card := by
  rw [gcd_perm h,G_append,Nat.add_sub_cancel_left]
  rfl

end Row
end GraphCounts.Decode

namespace GraphCounts.Decode
open Finset

def initialPrimes (n : ℕ) := (range n).filter Nat.Prime

theorem least_primes (n : ℕ) (s : Finset ℕ) (pr : ∀ x ∈ s, x.Prime)
    (hc : s.card = (initialPrimes n).card)
    (hs : ∑ x ∈ s, x ≤ ∑ x ∈ initialPrimes n, x) : s = initialPrimes n := by
  let t := initialPrimes n
  have h := card_sdiff_comm hc
  by_contra ne
  have hn : (t \ s).Nonempty := by
    by_contra! he
    exact ne (eq_of_subset_of_card_le (fun x hx => by
      by_contra hx'
      exact he ⟨x,mem_sdiff.mpr ⟨hx,hx'⟩⟩) hc.le).symm
  have a : ∑ x ∈ t \ s, x < ∑ _x ∈ t \ s, n := by
    have lt (x) (hx : x ∈ t \ s) := mem_range.mp (mem_filter.mp (mem_sdiff.mp hx).1).1
    obtain ⟨x,hx⟩ := hn
    exact sum_lt_sum (fun i hi => (lt i hi).le) ⟨x,hx,lt x hx⟩
  have b : ∑ _x ∈ s \ t, n ≤ ∑ x ∈ s \ t, x := by
    apply sum_le_sum
    intro x hx
    exact le_of_not_gt fun e => (mem_sdiff.mp hx).2
      (mem_filter.mpr ⟨mem_range.mpr e,pr x (mem_sdiff.mp hx).1⟩)
  rw [sum_const,smul_eq_mul] at a b
  change (s \ t).card = (t \ s).card at h
  have es := sum_sdiff (f := fun x : ℕ => x) (show s ∩ t ⊆ s from inter_subset_left)
  have et := sum_sdiff (f := fun x : ℕ => x) (show s ∩ t ⊆ t from inter_subset_right)
  rw [show s \ (s ∩ t) = s \ t by ext; simp] at es
  rw [show t \ (s ∩ t) = t \ s by ext; simp] at et
  change ∑ x ∈ s, x ≤ ∑ x ∈ t, x at hs
  rw [h] at b
  exact (not_lt_of_ge hs) (by rw [← es,← et]; exact Nat.add_lt_add_right (a.trans_le b) _)

theorem force_prefix (n : ℕ) (L : List ℕ) (pos : ∀ x ∈ L, 0 < x)
    (nf : 1 ∉ L) (len : L.length = (initialPrimes n).card)
    (mass : L.sum = ∑ x ∈ initialPrimes n, x)
    (score : G L L = L.sum + L.length*(L.length-1)) :
    L.Perm (initialPrimes n).toList := by
  have hp := (G_minimum L pos).2.mp score
  have pr (x) (hx : x ∈ L) := Nat.minFac_prime (show x ≠ 1 from fun e => nf (e ▸ hx))
  have nd : (L.map Nat.minFac).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    apply hp.imp_of_mem
    intro x y hx _ hc e
    have hd := Nat.dvd_gcd (Nat.minFac_dvd x) (show x.minFac ∣ y by rw [e]; exact Nat.minFac_dvd y)
    rw [hc.gcd_eq_one] at hd
    exact (pr x hx).ne_one (Nat.eq_one_of_dvd_one hd)
  have aux (R : List ℕ) (h : ∀ x ∈ R, 0 < x) :
      (R.map Nat.minFac).sum ≤ R.sum ∧ ((R.map Nat.minFac).sum = R.sum → R.map Nat.minFac = R) := by
    induction R with
    | nil => simp
    | cons x R ih =>
      obtain ⟨hx,hr⟩ := List.forall_mem_cons.mp h
      obtain ⟨hl,he⟩ := ih hr
      have := Nat.minFac_le hx
      rw [List.map_cons,List.sum_cons,List.sum_cons]
      exact ⟨by omega,fun e => congrArg₂ List.cons (by omega) (he (by omega))⟩
  have es : ∑ x ∈ (L.map Nat.minFac).toFinset, x = (L.map Nat.minFac).sum :=
    (List.sum_toFinset id nd).trans (by rw [List.map_id_fun]; rfl)
  have eq := least_primes n (L.map Nat.minFac).toFinset (by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    exact pr y hy) (by rw [List.toFinset_card_of_nodup nd,List.length_map,len])
    (by rw [es,← mass]; exact (aux L pos).1)
  rw [eq,← mass] at es
  have e := (aux L pos).2 es.symm
  rw [e] at nd eq
  exact List.perm_ext_iff_of_nodup nd (nodup_toList _ ) |>.mpr
    (fun x => by rw [mem_toList,← eq,List.mem_toFinset])

end GraphCounts.Decode
