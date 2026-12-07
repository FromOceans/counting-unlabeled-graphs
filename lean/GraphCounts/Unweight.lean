import GraphCounts.JointMarks

namespace GraphCounts.Mark
noncomputable section
open Finset Decode
variable {t n c o : ℕ} {R : Shape}

def stretch (t : ℕ) (R : Shape) : Shape := dilate t R.toList

theorem stretch_list (t : ℕ) (R : Shape) :
    (stretch t R).toList.Perm (dilate t R.toList) :=
  Multiset.coe_eq_coe.mp (Multiset.coe_toList _)

theorem stretch_pos (ht : 0 < t) (h : Positive R) : Positive (stretch t R) := by
  intro x hx
  change x ∈ R.toList.map (t * ·) at hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  exact Nat.mul_pos ht (h _ (Multiset.mem_toList.mp hy))

theorem stretch_sum (t : ℕ) (R : Shape) : (stretch t R).sum = t*R.sum := by
  have aux (L : List ℕ) : (dilate t L).sum = t*L.sum := by
    induction L with
    | nil => simp [dilate]
    | cons x L ih =>
      change t*x + (dilate t L).sum = _
      rw [ih,List.sum_cons,mul_add]
  rw [stretch,Multiset.sum_coe,aux,Multiset.sum_toList]

theorem stretch_number (ht : 0 < t) (hp : Positive R) :
    number (stretch t R) * R.sum.factorial * t^R.card =
      (t*R.sum).factorial * number R := by
  have he := number_z (stretch_pos ht hp)
  rw [stretch_sum,z_perm (stretch_list _ _),z_dilate _ _ ht,Multiset.length_toList] at he
  rw [← he,← number_z hp]
  ring

theorem stretch_weight (ht : t%2 = 1) (hp : Positive R) :
    wt (stretch t R) * (R.sum.factorial * t^R.card) =
      (t*R.sum).factorial * 2^((t/2)*oddCount R.toList) *
        (number R * (2^t)^energy R.toList) := by
  unfold wt
  rw [energy_perm (stretch_list _ _),energy_dilate _ _ ht,pow_add,pow_mul]
  have he := stretch_number (t := t) (by omega) hp
  calc
    _ = (number (stretch t R) * R.sum.factorial * t^R.card) *
        ((2^t)^energy R.toList * 2^((t/2)*oddCount R.toList)) := by ring
    _ = _ := by rw [he]; ring

/-- Normalize an entire odd-count class in one exact division. -/
theorem unweight_sum (ht : t%2 = 1) (s : Finset Shape)
    (hs : ∀ R ∈ s, R ∈ types n c ∧ oddCount R.toList = o) :
    (∑ R ∈ s, wt (stretch t R)) * (n.factorial * t^c) /
      ((t*n).factorial * 2^((t/2)*o)) =
      ∑ R ∈ s, number R * (2^t)^energy R.toList := by
  apply Nat.div_eq_of_eq_mul_right (Nat.mul_pos (Nat.factorial_pos _) (Nat.two_pow_pos _))
  rw [sum_mul,mul_sum]
  apply sum_congr rfl
  intro R hR
  obtain ⟨hm,ho⟩ := hs R hR
  obtain ⟨hp,hn,hc⟩ := mem_types.mp hm
  simpa only [hn,hc,ho] using stretch_weight ht hp

theorem stretch_inj (ht : 0 < t) : Function.Injective (stretch t) := by
  intro R S he
  have hp := Multiset.coe_eq_coe.mp he
  apply Multiset.ext.mpr
  intro x
  have hx := hp.count_eq (t*x)
  rw [multiplicity t x _ ht,multiplicity t x _ ht] at hx
  simpa only [← Multiset.coe_count,Multiset.coe_toList] using hx

theorem stretch_image (ht : 0 < t) (n c : ℕ) :
    (types n c).image (stretch t) =
      (types (t*n) c).filter (fun M => F t M.toList = t*c) := by
  ext M
  rw [mem_image,mem_filter,mem_types]
  constructor
  · rintro ⟨R,hr,rfl⟩
    obtain ⟨hp,hn,hc⟩ := mem_types.mp hr
    have hcard : (stretch t R).card = c := by simp [stretch,dilate,hc]
    refine ⟨⟨stretch_pos ht hp,by rw [stretch_sum,hn],hcard⟩,?_⟩
    have he := ((stretch_list t R).map (Nat.gcd t)).sum_eq
    change F t (stretch t R).toList = F t (dilate t R.toList) at he
    rw [he,(F_max t _ ht).mpr ⟨R.toList,rfl⟩]
    simp [dilate,hc]
  · rintro ⟨⟨hp,hs,hc⟩,hf⟩
    obtain ⟨L,hl⟩ := (F_max t M.toList ht).mp (by simpa [hc] using hf)
    let R : Shape := L
    have he : stretch t R = M := by
      have hperm : R.toList.Perm L := Multiset.coe_eq_coe.mp (Multiset.coe_toList R)
      exact (Multiset.coe_eq_coe.mpr (hperm.map (t * ·))).trans
        (by change (dilate t L : Shape) = M; rw [← hl,Multiset.coe_toList])
    refine ⟨R,mem_types.mpr ⟨?_,?_,?_⟩,he⟩
    · intro x hx
      have hm : t*x ∈ M := by
        rw [← he]
        exact List.mem_map.mpr ⟨x,Multiset.mem_toList.mpr hx,rfl⟩
      exact Nat.pos_of_ne_zero (fun hz => by have := hp _ hm; simp [hz] at this)
    · apply Nat.mul_left_cancel ht
      rw [← stretch_sum,he,hs]
    · rw [← he] at hc
      simpa [stretch,dilate] using hc

end
end GraphCounts.Mark
