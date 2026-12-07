import GraphCounts.OrbitHistogram

/-! Scale the marks as well as the cycle lengths. Including 1 and 2
enforces divisibility and fixes parity without any coprimality assumptions. -/
namespace GraphCounts.Mark.Joint
open Finset Decode

def multAt (t : ℕ) (m : ℕ → ℕ) (j : ℕ) := m (j/t)
def sumAt (t : ℕ) (f : ℕ → ℕ) (j : ℕ) := t*f (j/t)

variable {n c t : ℕ} {L : List ℕ} (m f : ℕ → ℕ)

theorem scaled_test (ht : 0 < t) (R : Shape) :
    test (dilate t L) (multAt t m) (sumAt t f) (stretch t R) ↔ test L m f R := by
  have hm (x) : (stretch t R).count (t*x) = R.count x := by
    rw [stretch,Multiset.coe_count,multiplicity _ _ _ ht]
    simpa using (Multiset.coe_count x R.toList).symm
  have hf (x) : F (t*x) (stretch t R).toList = t*F x R.toList :=
    ((stretch_list t R).map (Nat.gcd (t*x))).sum_eq.trans (F_dilate t x R.toList)
  simp only [test,dilate,List.all_map,Function.comp_apply,List.all_eq_true,decide_eq_true_eq,
    hm,hf,multAt,sumAt,Nat.mul_div_cancel_left _ ht,Nat.mul_right_inj ht.ne']

def unweighted (n c t : ℕ) (L : List ℕ) (m f : ℕ → ℕ)
    (v : ↥(queries (dilate t L) (t*n) c) → ℕ) (i : ℕ) :=
  let z := decode (dilate t L) (t*n) c (multAt t m) (sumAt t f) v
  (z * (n.factorial * t^c) / ((t*n).factorial * 2^((t/2)*(2*c-f 2))) / (2^t)^i) % (2^t)

theorem unweighted_correct (ht : t%2 = 1) (hb : n.factorial < 2^t)
    (hc : c ≤ n) (hn : L.Nodup) (h1 : 1 ∈ L) (h2 : 2 ∈ L) (hf : f 1 = c)
    (valid : ∀ e ∈ L, 0 < e ∧ m e ≤ c ∧ f e ≤ e*c)
    (v : ↥(queries (dilate t L) (t*n) c) → ℕ) (hv : ∀ j, v j = a j.val) (i : ℕ) :
    unweighted n c t L m f v i =
      ((univ : Finset (PermN n)).filter (fun p => cycles p = c ∧
        test L m f (shape p).parts ∧ E p = i)).card := by
  have hp : 0 < t := by omega
  let P := fun R : Shape => test (dilate t L) (multAt t m) (sumAt t f) R = true
  let s := (types n c).filter (fun R => test L m f R)
  have hs (R) (hr : R ∈ s) : R ∈ types n c ∧ oddCount R.toList = 2*c-f 2 := by
    obtain ⟨hm,he⟩ := mem_filter.mp hr
    simp only [test,List.all_eq_true,decide_eq_true_eq] at he
    have ho := odd_F R.toList
    rw [Multiset.length_toList,(mem_types.mp hm).2.2,(he 2 h2).2] at ho
    exact ⟨hm,by omega⟩
  have tr (R) (hr : R ∈ types n c) : P (stretch t R) ↔ R ∈ s := by
    simp only [P,s,mem_filter,hr,true_and,scaled_test m f hp]
  have forced (R) (h : P R) : F t R.toList = t*c := by
    simp only [P,test,List.all_eq_true,decide_eq_true_eq] at h
    have hh := (h (t*1) (List.mem_map.mpr ⟨1,h1,rfl⟩)).2
    rw [sumAt,Nat.mul_div_cancel_left _ hp,hf,mul_one] at hh
    exact hh
  have hv' : ∀ e ∈ dilate t L, 0 < e ∧ multAt t m e ≤ c ∧ sumAt t f e ≤ e*c := by
    intro e he
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
    obtain ⟨ha,hm,hh⟩ := valid x hx
    simp only [multAt,sumAt,Nat.mul_div_cancel_left _ hp,mul_assoc]
    exact ⟨Nat.mul_pos hp ha,hm,Nat.mul_le_mul_left t hh⟩
  have hd : (dilate t L).Nodup := hn.map (fun _ _ h => Nat.mul_left_cancel hp h)
  have he : decode (dilate t L) (t*n) c (multAt t m) (sumAt t f) v =
      refined (t*n) c (fun R => F t R.toList = t*c ∧ P R) := by
    rw [joint_marks _ _ (hc.trans (Nat.le_mul_of_pos_left _ hp)) hd hv' v hv,refined]
    apply sum_congr _ (fun _ _ => rfl)
    ext p
    simp only [mem_filter,mem_univ,true_and]
    exact and_congr_right fun _ => ⟨fun h => ⟨forced _ h,h⟩,fun h => h.2⟩
  simp only [unweighted,he]
  rw [refined_histogram ht hb s hs P tr i]
  congr 1
  ext p
  have hm : (shape p).parts ∈ types n c ↔ cycles p = c := by
    rw [mem_types,shape_cycles]
    exact ⟨fun h => h.2.2,fun h => ⟨fun _ hx => (shape p).parts_pos hx,(shape p).parts_sum,h⟩⟩
  simp only [selected,s,mem_filter,mem_univ,true_and,hm,and_assoc]

/-- An explicit quadratic odd dilation, avoiding prime search. -/
theorem concrete_radix (n : ℕ) :
    (2*(n*n)+1)%2 = 1 ∧ n.factorial < 2^(2*(n*n)+1) := by
  refine ⟨by omega,?_⟩
  have ha := (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left
    (show n ≤ 2^n from Nat.lt_two_pow_self.le) n)
  rw [← pow_mul] at ha
  exact lt_of_le_of_lt ha (Nat.pow_lt_pow_right (by decide) (by omega))

end GraphCounts.Mark.Joint
