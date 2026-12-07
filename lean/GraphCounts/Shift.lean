import GraphCounts.Restrict

/-! Transport all earlier conditions when a new marked length is added. -/
namespace GraphCounts.Mark.Joint
open Finset Decode

noncomputable def test (L : List ℕ) (m f : ℕ → ℕ) (R : Shape) :=
  L.all (fun e => decide (R.count e = m e ∧ F e R.toList = f e))

noncomputable def prior (d c : ℕ) (L : List ℕ) (m f : ℕ → ℕ) (R : Shape) :=
  L.all (fun e => decide (R.count e = m e ∧
    F e R.toList + c*Nat.gcd e d = f e + R.card*Nat.gcd e d))

def shift (d c C : ℕ) (f : ℕ → ℕ) (e : ℕ) := f e + (C-c)*Nat.gcd e d

noncomputable def joint (n c : ℕ) (L : List ℕ) (m f : ℕ → ℕ) :=
  refined n c (fun R => test L m f R)

variable {L : List ℕ} {d n c C : ℕ} {R : Shape} (m f : ℕ → ℕ)

theorem prior_iff (hd : d ∉ L) (hc : c ≤ C) (hr : R.card = C) :
    prior d c L m f (strip d R) = true ↔ test L m (shift d c C f) R = true := by
  simp only [prior,test,List.all_eq_true,decide_eq_true_eq]
  apply forall_congr'
  intro e
  apply forall_congr'
  intro he
  have hn : e ≠ d := fun h => hd (h ▸ he)
  have ha : (strip d R).count e = R.count e := by simp [strip,hn]
  have hb : F e R.toList = R.count d * Nat.gcd e d + F e (strip d R).toList := by
    have hp := list_addBack d (R.count d) (strip d R)
    rw [strip_decomp] at hp
    exact ((hp.map (Nat.gcd e)).sum_eq).trans (restore e d (R.count d) (strip d R).toList)
  have ht := strip_count d R
  rw [hr] at ht
  have hh := congrArg (fun j => j * Nat.gcd e d) ht
  dsimp only at hh
  have hy := Nat.mul_le_mul_right (Nat.gcd e d) hc
  rw [add_mul] at hh
  rw [ha,hb,shift,Nat.sub_mul]
  exact and_congr_right fun _ => by omega

theorem value_eq (hd : d ∉ L) (hc : c ≤ C) (N : ℕ) :
    Slice.value (prior d c L m f) N C d = joint N C L m (shift d c C f) := by
  rw [Slice.value,joint,refined_types,refined_types]
  apply sum_congr _ (fun _ _ => rfl)
  ext R
  simp only [mem_filter]
  exact and_congr_right fun h => prior_iff m f hd hc (mem_types.mp h).2.2

theorem joint_step (hd : 0 < d) (hc : c ≤ n) (hn : d ∉ L) (hm : m d ≤ c) (hf : f d ≤ d*c)
    (v : Fin ((Plan.make n c d).B+1) → ℕ)
    (hv : ∀ j, let p := Plan.make n c d
               v j = joint (p.N j) (p.C j) L m (shift d c (p.C j) f)) :
    refineStep (Plan.make n c d) v (c-m d) (d*c-f d) = joint n c (d::L) m f := by
  let p := Plan.make n c d
  have g : p.Good := Plan.good_make hd hc
  have ha (j : Fin (p.B+1)) : v j = Slice.value (prior d c L m f) (p.N j) (p.C j) d := by
    have hle : c ≤ p.C j := g.cB.trans (g.BC j)
    rw [value_eq m f hn hle]; exact hv j
  have he := Slice.step_correct (prior d c L m f) g v ha (b := c-m d) (h := d*c-f d)
    (show c-m d ≤ c from Nat.sub_le _ _) (show d*c-f d ≤ d*c from Nat.sub_le _ _)
  change _ = Slice.part _ n c d (c-m d) (d*c-f d) at he
  rw [he,Slice.part_eq _ hd (Nat.sub_le _ _) (Nat.sub_le _ _),
    Nat.sub_sub_self hm,Nat.sub_sub_self hf,joint,refined_types,refined_types]
  apply sum_congr _ (fun _ _ => rfl)
  ext R
  simp only [mem_filter]
  apply and_congr_right
  intro h
  have hx := prior_iff m f hn (le_refl c) (mem_types.mp h).2.2
  have hid : shift d c c f = f := by funext e; simp [shift]
  rw [hid] at hx
  simp only [hx,test,List.all_cons,Bool.and_eq_true,decide_eq_true_eq]

end GraphCounts.Mark.Joint
