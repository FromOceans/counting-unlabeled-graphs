import GraphCounts.Slice

namespace GraphCounts.Mark
open Finset Decode Plan

def refineStep (p : Plan) (v : Fin (p.B+1) → ℕ) (b h : ℕ) :=
  p.n.factorial * 2^U p.d p.c * p.recoverT v b h / den p.n p.c p.d b h

namespace Slice
noncomputable section
variable (P : Shape → Bool) {p : Plan}

theorem sample_correct (g : Good p) (v : Fin (p.B+1) → ℕ)
    (hv : ∀ j, v j = value P (p.N j) (p.C j) p.d) {h : ℕ} (hh : h ≤ p.H) (j : ℕ) (hj : j ≤ p.B) :
    sample p v h j = binEval (factor P (p.N 0) (p.C 0) p.d p.S p.B h) p.B (p.x+j) := by
  rw [sample,dif_pos (show j < p.B+1 by omega),hv,read P (g.window j hj) hh]
  unfold poly binEval
  apply sum_congr rfl
  intro b hb
  have ht : b ≤ p.B := by have := mem_range.mp hb; omega
  have he : p.N j + p.d*p.C 0 = p.N 0 + p.d*p.C j := by
    have := g.diagonal j; have := g.diagonal 0; omega
  rw [diagonal P (ht.trans (g.BC j)) (ht.trans (g.BC 0)) he]
  rfl

theorem recoverT_correct (g : Good p) (v : Fin (p.B+1) → ℕ)
    (hv : ∀ j, v j = value P (p.N j) (p.C j) p.d) {b h : ℕ} (hb : b ≤ p.c) (hh : h ≤ p.H) :
    recoverT p v b h = total P p.n p.c p.d b h := by
  have hb' := hb.trans g.cB
  have hc := hb'.trans (g.BC 0)
  have hs : sizeAt p.n p.c p.d b ≤ p.S := by
    rw [size_diagonal hb hc (g.diagonal 0)]
    exact (g.window 0 (Nat.zero_le _)).capacity b hb'
  rw [recoverT,interpolate_correct (sample_correct P g v hv hh) b hb',
      ← diagonal P hb hc (g.diagonal 0),factor,Nat.mul_div_cancel_left _ (multiplier_pos g.pos hs)]

theorem step_correct (g : Good p) (v : Fin (p.B+1) → ℕ)
    (hv : ∀ j, v j = value P (p.N j) (p.C j) p.d) {b h : ℕ} (hb : b ≤ p.c) (hh : h ≤ p.H) :
    refineStep p v b h = part P p.n p.c p.d b h := by
  rw [refineStep,recoverT_correct P g v hv hb hh,← transport P _ _ _ _ _ g.pos hb,
    Nat.mul_div_cancel _ (den_pos _ _ _ _ _ g.pos)]

theorem part_eq {n c d b h : ℕ} (hd : 0 < d) (hb : b ≤ c) (hh : h ≤ d*c) :
    part P n c d b h =
      refined n c (fun m => (m.count d = c-b ∧ F d m.toList = d*c-h) ∧ P (strip d m)) := by
  rw [refined_types]
  let s := (types n c).filter (fun m => (strip d m).card = b)
  let G := fun m : Shape => F d m.toList = d*c-h ∧ P (strip d m)
  have he : (types n c).filter
      (fun m => (m.count d = c-b ∧ F d m.toList = d*c-h) ∧ P (strip d m)) = s.filter G := by
    ext m
    simp only [s,G,mem_filter]
    have ha := strip_count d m
    by_cases hm : m ∈ types n c
    · have hc := (mem_types.mp hm).2.2
      have eq : m.count d = c-b ↔ (strip d m).card = b := by omega
      simp only [hm,true_and,eq,and_assoc]
    · simp [hm]
  rw [he,sum_filter]
  have ht := rest_sum (n := n) hd hb (fun m => if G m then wt m else 0)
  change part P n c d b h = ∑ m ∈ s, if G m then wt m else 0
  rw [ht,part,bucket,sum_filter]
  apply sum_congr rfl
  intro R hR
  obtain ⟨hp,_,hc⟩ := mem_types.mp (mem_filter.mp hR).1
  have hu := loss_addBack hd hp (c-b)
  rw [hc,Nat.sub_add_cancel hb] at hu
  have hi : G (addBack d (c-b) R) ↔ loss d R.toList = h ∧ P R := by
    unfold G
    rw [strip_addBack (mem_filter.mp hR).2.1]
    exact and_congr_left fun _ => by omega
  simp only [hi,ite_and]

end
end Slice
end GraphCounts.Mark
