import GraphCounts.SmallTail

namespace GraphCounts.Mark
noncomputable section
open Finset Decode
variable {N C d S B H δ t b : ℕ} {R : Shape}

theorem rest_card (N C d b : ℕ) : (rest N C d b).card ≤ (N+1)^b := by
  let X := ↥(rest N C d b)
  have len (x : X) : x.val.toList.length = b := by
    rw [Multiset.length_toList]
    exact (mem_types.mp (mem_filter.mp x.property).1).2.2
  let f : X → Fin b → Fin (N+1) := fun x i =>
    ⟨x.val.toList[i.val]'(by rw [len]; exact i.isLt), by
      have hh := Multiset.le_sum_of_mem (Multiset.mem_toList.mp
        (List.getElem_mem (l := x.val.toList) (n := i.val) (by rw [len]; exact i.isLt)))
      have := (mem_types.mp (mem_filter.mp x.property).1).2.1
      omega⟩
  have inj : Function.Injective f := by
    intro x y h
    have eq : x.val.toList = y.val.toList := by
      apply List.ext_getElem ((len x).trans (len y).symm)
      intro i hx _
      exact congrArg Fin.val (congrFun h ⟨i,by rw [len] at hx; exact hx⟩)
    exact Subtype.ext (by simpa using congrArg (fun l : List ℕ => (l : Shape)) eq)
  have hh := Fintype.card_le_of_injective f inj
  simpa [X,Fintype.card_fun] using hh

theorem gap_arithmetic (w : Window N C d S B H δ t) (hb : B < b) {e : ℕ}
    (he : 4*e + b*C ≤ 4*U d C + 2*(δ+1)*C + b*δ) :
    3*(t*t) + 3*(t*b) + H*C + e + (t+2) ≤ U d C := by
  have h1 : 24*t + 2*δ ≤ C := by nlinarith [w.gap,w.smallDelta]
  have h2 : 32*(H+δ+1) ≤ b := w.threshold.trans hb.le
  have h3 := Nat.mul_le_mul_right b h1
  have h4 := Nat.mul_le_mul_right C h2
  nlinarith only [h3,h4,he,w.gap,Nat.zero_le (δ*C),Nat.zero_le (H*C),Nat.zero_le t]

theorem large_energy (w : Window N C d S B H δ t) (hb : B < b) (hc : b ≤ C)
    (hR : R ∈ rest N C d b) :
    3*(t*t) + 3*(t*b) + H*C + energy (addBack d (C-b) R).toList + (t+2) ≤ U d C := by
  obtain ⟨hr,hn,hle⟩ := mem_filter.mp hR
  obtain ⟨hp,hs,hcard⟩ := mem_types.mp hr
  let L := List.replicate (C-b) d ++ R.toList
  have he : (L : Multiset ℕ) = addBack d (C-b) R :=
    (Multiset.coe_eq_coe.mpr (list_addBack d (C-b) R).symm).trans (Multiset.coe_toList _)
  have hl : ∀ x ∈ L, 0 < x := by
    intro x hx
    exact positive_addBack w.pos hp (C-b) x (he ▸ (show x ∈ (L : Shape) from hx))
  have hlen : L.length = C := by
    rw [← Multiset.coe_card,he,addBack_card,hcard,Nat.sub_add_cancel hc]
  have hsum : L.sum = N := by
    rw [← Multiset.sum_coe,he,addBack_sum,hs,Nat.add_sub_of_le hle]
  have filt : R.toList.filter (fun x => x != d) = R.toList := by
    apply List.filter_eq_self.mpr
    intro x hx
    have h : x ≠ d := fun h => hn (h ▸ Multiset.mem_toList.mp hx)
    simp [h]
  have hres : residual d L = b := by
    simp [residual,L,filt,hcard]
  have ha := large_residual d δ L hl (by rw [hsum,hlen]; exact w.offsetHi)
    (by rw [hsum,hlen]; exact w.offsetLo)
  rw [hres,hlen] at ha
  rw [energy_perm (list_addBack _ _ _)]
  exact gap_arithmetic w hb ha

end
end GraphCounts.Mark
