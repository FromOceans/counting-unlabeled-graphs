import GraphCounts.PreparedJoint

/-! A uniform polynomial for the arithmetic used to prepare an entire
joint recursion tree, for any fixed upper bound on its depth. -/
namespace GraphCounts.Register.Code
open Arithmetic Mark.Joint Finset

theorem coordinate_cost (n c d j : ℕ) :
    cost (origin n c d).log ≤ cost (pointC n c d j).log ∧
    cost (pointC n c d j).log ≤ cost (pointN n c d j).log := by
  simp [pointC,pointN,Scalar.bin,Scalar.lit,cost]
  omega

def nodeCap (r : ℕ) := 4*Arithmetic.charge (r*r+r+1)

theorem nodeCap_poly : NatPolynomial nodeCap :=
  (NatPolynomial.const 4).mul
    (charge_poly.comp (((NatPolynomial.var.mul .var).add .var).add (.const 1)))

theorem prepared_bound (k : ℕ) :
    ∃ P, NatPolynomial P ∧ ∀ {L : List ℕ} {n c r : ℕ} {m f o : ℕ → ℕ},
      L.length ≤ k → Call.Small r ⟨L,n,c,m,f⟩ → Call.Valid o ⟨L,n,c,m,f⟩ →
      (prepared L n c m f).2 ≤ P r := by
  induction k with
  | zero =>
    refine ⟨_,leafCap_poly,?_⟩
    intro L n c r m f o hl s _
    obtain rfl := List.length_eq_zero_iff.mp (show L.length = 0 by omega)
    rw [prepared]
    exact leafFees_bound s.1 s.2.1
  | succ k ih =>
    obtain ⟨P,hP,prev⟩ := ih
    obtain ⟨Q,hQ,pt⟩ := pointN_bound
    have row := (hQ.add hQ).add (((NatPolynomial.const k).mul updateCap_poly).add hP)
    have tree := (hQ.add nodeCap_poly).add ((NatPolynomial.var.add (.const 1)).mul row)
    refine ⟨_,leafCap_poly.add (tree.comp next_poly),?_⟩
    intro L n c r m f o hl s ok
    cases L with
    | nil =>
      rw [prepared]
      exact (leafFees_bound s.1 s.2.1).trans (Nat.le_add_right _ _)
    | cons d L =>
      obtain ⟨hn,hc,hs⟩ := s
      obtain ⟨hd,ht⟩ := List.forall_mem_cons.mp hs
      have len := Nat.le_of_succ_le_succ hl
      let p := Mark.Plan.make n c d
      let R := nextSize r
      have fit : Mark.Fits p R := Mark.fits_make hn hc hd
      have sub : r ≤ R := Nat.le_add_right _ _
      have a := hn.trans sub
      have b := hc.trans sub
      have e := hd.trans sub
      have u := pt a b e (Nat.zero_le R)
      obtain ⟨_,hx,hy⟩ := ok.valid d (by simp)
      simp only [prepared,material_eq,pointN_val,pointC_val]
      apply le_trans _ (Nat.le_add_left _ _)
      apply Nat.add_le_add (Nat.add_le_add
        (((coordinate_cost n c d 0).1.trans (coordinate_cost n c d 0).2).trans u)
        (node_bound b e fit.B hx hy))
      have hrow (i : Fin (p.B+1)) :
          let C := p.C i
          let cache := markCache d c C f L
          (cost (pointN n c d i).log + cost (pointC n c d i).log) +
            (markFee cache + (prepared L (p.N i) C m (markRead cache)).2) ≤
          Q R + Q R + (k*updateCap R + P R) := by
        have hi := Nat.le_of_lt_succ i.isLt
        have v := pt a b e (hi.trans fit.B)
        have w : ∀ j ∈ L, j ≤ R ∧ f j ≤ j*c := fun j hj =>
          ⟨(ht j hj).trans sub,(ok.valid j (List.mem_cons_of_mem _ hj)).2.2⟩
        have z := markFee_bound e b (fit.C i hi) w
        exact Nat.add_le_add (Nat.add_le_add v ((coordinate_cost n c d i).2.trans v))
          (Nat.add_le_add (z.trans (Nat.mul_le_mul_right _ len))
            (prev len ⟨fit.N i hi,fit.C i hi,fun j hj => (w j hj).1⟩ (cache_valid ok i)))
      have t := sum_le_sum (s := univ) (fun i _ => hrow i)
      rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at t
      exact t.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right fit.B 1))

end GraphCounts.Register.Code
