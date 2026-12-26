import GraphCounts.FamilyRecurrence

/-! Store consecutive rows of the associated Stirling numbers. The
width is fixed in advance, and the last column only needs itself
and its left neighbor from earlier rows. -/
namespace GraphCounts.BitLayer.Extremal

def counts (m : ℕ) : ℕ → Array ℕ × Array ℕ
  | 0 => (rowOf m (fun k => if k = 0 then 1 else 0), rowOf m (fun _ => 0))
  | s+1 =>
    let r := counts m s
    (r.2, rowOf m (fun k => if k = 0 then 0 else
      (s+1)*(atIdx r.2 k + atIdx r.1 (k-1))))

theorem counts_ok (m s : ℕ) : ∀ k < m,
    atIdx (counts m s).1 k = deranged s k ∧
    atIdx (counts m s).2 k = deranged (s+1) k := by
  induction s with
  | zero =>
    intro k b
    rw [counts]
    simp only [read_row _ b]
    cases k <;> simp [deranged]
  | succ s ih =>
    intro k b
    rw [counts]
    refine ⟨(ih k b).2,?_⟩
    simp only [read_row _ b]
    cases k with
    | zero => rw [if_pos rfl,deranged]
    | succ k =>
      rw [if_neg (Nat.succ_ne_zero _),Nat.add_sub_cancel,(ih (k+1) b).2,
        (ih k (by omega)).1]
      conv_rhs => rw [deranged]

def familySize (d k : ℕ) := atIdx (counts (k+1) (d+k)).1 k

theorem size_ok (d k : ℕ) : familySize d k = (family d k).card :=
  ((counts_ok (k+1) (d+k) k (Nat.lt_succ_self _)).1).trans (family_card d k).symm

theorem table_cap {d k t : ℕ} (u : Upper d k (2*(k.choose 2 + t + 1)))
    (a : 0 < k) :
    Short.reduced d (d+k) < 2^((familySize d k).size+t) := by
  rw [size_ok,pow_add]
  exact (family_bound u a).trans_lt
    (Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self _) (Nat.two_pow_pos _))

end GraphCounts.BitLayer.Extremal
