import GraphCounts.BulkDecoder
import GraphCounts.Restore

/-! Peel off a whole length at once, using remaining labels instead of
accumulated labels. The product of factorial ratios telescopes either way. -/
namespace GraphCounts.BitLayer.BulkDP
open Mark Decode

def factor (s i r : ℕ) := s.factorial / ((s-i*r).factorial * (i^r*r.factorial))

theorem factor_exact {s i r : ℕ} (h : 2 ≤ i) (l : i*r ≤ s) :
    factor s i r * ((s-i*r).factorial * (i^r*r.factorial)) = s.factorial := by
  have u : (List.replicate r i).sum = i*r := by rw [List.sum_replicate_nat,mul_comm]
  have e := class_size s (List.replicate r i) (u.trans_le l)
    (fun x hx => by rwa [List.eq_of_mem_replicate hx])
  have w : z (List.replicate r i) = i^r*r.factorial := by
    simpa [z] using z_restore i r [] (by simp)
  rw [u,z_restore 1 _ _ (by
    intro a
    have := List.eq_of_mem_replicate a
    omega),one_pow,one_mul,w] at e
  exact Nat.div_mul_cancel ⟨_,by rw [mul_comm]; exact e.symm⟩

theorem factor_number {s i r : ℕ} {R : Shape} (h : 2 ≤ i) (l : i*r ≤ s)
    (p : Positive R) (n : i ∉ R) (v : R.sum = s-i*r) :
    number (addBack i r R) = factor s i r * number R := by
  have hl : 0 < i := by omega
  have u := number_addBack hl p n r
  rw [v,addBack_sum,v,Nat.add_sub_of_le l,← factor_exact h l] at u
  have pos : 0 < (s-i*r).factorial * (i^r*r.factorial) :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.mul_pos (pow_pos hl _) (Nat.factorial_pos _))
  apply Nat.eq_of_mul_eq_mul_right pos
  linear_combination (norm := ring) u

noncomputable def field (f : ℕ → ℕ) (R : Shape) := (R.toList.map f).sum
def update (f : ℕ → ℕ) (i r j : ℕ) := f j + r*Nat.gcd i j

theorem field_add (f : ℕ → ℕ) (i r : ℕ) (R : Shape) :
    field f (addBack i r R) = r*f i + field f R := by
  unfold field
  rw [((list_addBack i r R).map f).sum_eq,List.map_append,List.map_replicate,
    List.sum_append,List.sum_replicate_nat]

theorem field_update (f : ℕ → ℕ) (i r : ℕ) (R : Shape) :
    field (update f i r) R = field f R + r*F i R.toList := by
  unfold field F
  generalize R.toList = L
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.map_cons,List.sum_cons,update] at *
    rw [ih]
    ring

theorem cycle_energy (i r : ℕ) (R : Shape) :
    Decode.energy (addBack i r R).toList =
      Decode.energy R.toList + U i r + r*F i R.toList := by
  rw [energy_perm (list_addBack _ _ _)]
  induction r with
  | zero => simp [U]
  | succ r ih =>
    have h : F i (List.replicate r i ++ R.toList) = r*i+F i R.toList := by
      simp [F]
    rw [List.replicate_succ,List.cons_append,Decode.energy,ih,h]
    unfold U
    rw [Nat.choose_succ_succ]
    simp only [Nat.choose_one_right]
    ring

end GraphCounts.BitLayer.BulkDP
