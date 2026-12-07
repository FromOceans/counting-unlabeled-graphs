import GraphCounts.Residual

/-! Exact weight transport under restoration, with all denominators cleared. -/
namespace GraphCounts.Mark
noncomputable section
open Finset Decode
variable {n c d b h r : ℕ} {R : Shape}

theorem list_addBack (d r : ℕ) (R : Shape) :
    (addBack d r R).toList.Perm (List.replicate r d ++ R.toList) := by
  apply Multiset.coe_eq_coe.mp
  rw [Multiset.coe_toList,← Multiset.coe_add,Multiset.coe_replicate,Multiset.coe_toList]
  rfl

theorem z_addBack (hn : d ∉ R) (r : ℕ) :
    z (addBack d r R).toList = d^r * r.factorial * z R.toList := by
  rw [z_perm (list_addBack _ _ _),z_restore _ _ _ (by simpa using hn)]

theorem number_addBack (hd : 0 < d) (hp : Positive R) (hn : d ∉ R) (r : ℕ) :
    number (addBack d r R) * R.sum.factorial * (d^r*r.factorial) =
      (addBack d r R).sum.factorial * number R := by
  have ha := number_z (positive_addBack hd hp r)
  rw [z_addBack hn] at ha
  rw [← number_z hp, ← ha]
  ring

theorem energy_addBack (hd : 0 < d) (hp : Positive R) (r : ℕ) :
    energy (addBack d r R).toList + (U d R.card + loss d R.toList*r) =
      energy R.toList + U d (R.card+r) := by
  rw [energy_perm (list_addBack _ _ _),← add_assoc]
  simpa using energy_restore d r R.toList hd
    (fun x hx => hp x (Multiset.mem_toList.mp hx))

theorem weight_addBack (hd : 0 < d) (hp : Positive R) (hn : d ∉ R) (r : ℕ) :
    wt (addBack d r R) * (R.sum.factorial * (d^r*r.factorial) *
      2^(U d R.card + loss d R.toList*r)) =
      (addBack d r R).sum.factorial * 2^U d (R.card+r) * wt R := by
  have he := congrArg (fun j => (2 : ℕ)^j) (energy_addBack hd hp r)
  dsimp only at he
  rw [Nat.pow_add,Nat.pow_add (m := energy R.toList)] at he
  unfold wt
  calc
    _ = (number (addBack d r R) * R.sum.factorial * (d^r*r.factorial)) *
        (2^energy (addBack d r R).toList * 2^(U d R.card + loss d R.toList*r)) := by ring
    _ = _ := by rw [number_addBack hd hp hn,he]; ring

def bucket (n c d b h : ℕ) :=
  (rest n c d b).filter (fun R => loss d R.toList = h)

def T (n c d b h : ℕ) := ∑ R ∈ bucket n c d b h, wt R
def contribution (n c d b h : ℕ) := ∑ R ∈ bucket n c d b h, wt (addBack d (c-b) R)
def den (n c d b h : ℕ) :=
  (n-d*(c-b)).factorial * (d^(c-b)*(c-b).factorial) * 2^(U d b + h*(c-b))

theorem den_pos (n c d b h : ℕ) (hd : 0 < d) : 0 < den n c d b h := by
  have := Nat.factorial_pos (n-d*(c-b))
  have := Nat.factorial_pos (c-b)
  unfold den
  positivity

theorem transport (n c d b h : ℕ) (hd : 0 < d) (hb : b ≤ c) :
    contribution n c d b h * den n c d b h = n.factorial * 2^U d c * T n c d b h := by
  unfold contribution T
  rw [sum_mul,mul_sum]
  apply sum_congr rfl
  intro R hR
  obtain ⟨hm,hh⟩ := mem_filter.mp hR
  obtain ⟨hm,hn,hle⟩ := mem_filter.mp hm
  obtain ⟨hp,hs,hc⟩ := mem_types.mp hm
  have he := weight_addBack hd hp hn (c-b)
  rw [addBack_sum,hs,hc,hh,Nat.add_sub_of_le hle,Nat.add_sub_of_le hb] at he
  exact he

theorem A_buckets (n c d : ℕ) (hd : 0 < d) :
    A n c = ∑ b ∈ range (c+1), ∑ h ∈ range (d*b+1), contribution n c d b h := by
  rw [A_types,decompose n c d hd wt]
  apply sum_congr rfl
  intro b _
  symm
  apply sum_fiberwise_of_maps_to (g := fun R : Shape => loss d R.toList)
  intro R hR
  have hc := (mem_types.mp (mem_filter.mp hR).1).2.2
  unfold loss
  rw [Multiset.length_toList,hc]
  exact mem_range.mpr (by omega)

theorem anchor_identity (n c d : ℕ) (hd : 0 < d) :
    A n c = ∑ b ∈ range (c+1), ∑ h ∈ range (d*b+1),
      n.factorial * 2^U d c * T n c d b h / den n c d b h := by
  rw [A_buckets n c d hd]
  apply sum_congr rfl
  intro b hb
  apply sum_congr rfl
  intro h _
  rw [← transport n c d b h hd (by have := mem_range.mp hb; omega),
    Nat.mul_div_cancel _ (den_pos _ _ _ _ _ hd)]

theorem same_diagonal {N C : ℕ} (hb : b ≤ c) (hB : b ≤ C)
    (he : n + d*C = N + d*c) : T n c d b h = T N C d b h := by
  have hf := Nat.mul_sub_left_distrib d c b
  have hg := Nat.mul_sub_left_distrib d C b
  have hh := Nat.mul_le_mul_left d hb
  have hi := Nat.mul_le_mul_left d hB
  have hsize : n-d*(c-b) = N-d*(C-b) := by omega
  have hok : d*(c-b) ≤ n ↔ d*(C-b) ≤ N := by omega
  simp only [T,bucket,rest,hsize,hok]

end
end GraphCounts.Mark
