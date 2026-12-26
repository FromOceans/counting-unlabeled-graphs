import GraphCounts.SplitWitness

/-! A single bit at exactly half the certificate length. The length
depends only on the length of the input. Positions start at zero. -/
namespace GraphCounts.Padding
open While While.Params Binary BitLayer Mark.Joint

def MiddleE (L : Word → Prop) :=
  ∃ (r k : ℕ → ℕ) (b : NatPolynomial r) (_ : NatPolynomial k) (P : Sample r → Prop),
    (∀ s, r s = 2*k s) ∧ (binaryCert b).Checks P ∧
    ∀ x, L x ↔ bit (Nat.card {w : Fin (r (scale x)) → Bool // P ⟨x,w⟩}) (k (scale x)) = 1

theorem middle_in_bit {L : Word → Prop} (h : MiddleE L) : BitE L := by
  obtain ⟨r,k,b,c,P,_,v,e⟩ := h
  exact ⟨_,_,⟨r,b,P,v,fun _ => rfl⟩,scale_small.poly c,e⟩

theorem move_bit (u j k : ℕ) (b : j ≤ k) :
    bit (u * 2^(k-j)) k = bit u j := by
  have h : 2^k = 2^j * 2^(k-j) := by rw [← pow_add,Nat.add_sub_of_le b]
  unfold bit
  rw [h,Nat.mul_div_mul_right _ _ (Nat.two_pow_pos _)]

variable {q t : ℕ → ℕ} {j : Word → ℕ}

def multiply (P : Sample q → Prop) (d : Word → ℕ) (t : ℕ → ℕ)
    (z : Sample (fun n => q n + t n)) :=
  together (fun w => P ⟨z.1,w⟩)
    (fun w : Fin (t (scale z.1)) → Bool => value (List.ofFn w) < 2^d z.1) z.2

theorem test_multiply (b : NatPolynomial q) (c : NatPolynomial t)
    {P : Sample q → Prop} (v : (binaryCert b).Checks P) (u : input.Small j) :
    (binaryCert (b.add c)).Checks (multiply P j t) := by
  have a := restrict_check b (b.add c) (fun _ => Nat.le_add_right _ _) v
  have i := Preserves.small (first_input (b.add c)) u
  exact a.and (test_rank (Large.shift i) (suffix_easy b c))

theorem multiply_count (P : Sample q → Prop) (d : Word → ℕ) (t : ℕ → ℕ)
    (x : Word) (h : d x ≤ t (scale x)) :
    Nat.card {w : Fin (q (scale x) + t (scale x)) → Bool // multiply P d t ⟨x,w⟩} =
    Nat.card {w : Fin (q (scale x)) → Bool // P ⟨x,w⟩} * 2^d x := by
  dsimp only [multiply]
  rw [together_count,rank_count (Nat.pow_le_pow_right (by decide : 0 < 2) h)]

theorem bit_in_middle {L : Word → Prop} (h : BitE L) : MiddleE L := by
  obtain ⟨f,j,⟨q,b,P,v,e⟩,u,g⟩ := h
  obtain ⟨p,c,m⟩ := u.bound
  let k := fun n => q n + p n
  let r := fun n => k n + p n
  let d := fun x => k (scale x) - j x
  have s : input.Small d := (scale_small.poly (b.add c)).sub u
  refine ⟨_,k,_,b.add c,multiply P d r,?_,test_multiply b ((b.add c).add c) v s,?_⟩
  · intro n
    dsimp only [r,k]
    omega
  · intro x
    have a : j x ≤ k (scale x) := (m x).trans (Nat.le_add_left _ _)
    have w : d x ≤ r (scale x) := (Nat.sub_le _ _).trans (Nat.le_add_right _ _)
    rw [g,multiply_count P d r x w,← e,move_bit _ _ _ a]

theorem middle_eq_bit : MiddleE = BitE :=
  funext fun _ => propext ⟨middle_in_bit,bit_in_middle⟩

theorem graph_iff_middle : GraphTapePoly ↔ DetE = MiddleE := by
  rw [middle_eq_bit,graph_iff_BitE]

theorem middle_hardness_iff : ¬ GraphTapePoly ↔ DetE ≠ MiddleE :=
  not_congr graph_iff_middle

theorem binary_probe_middle : MiddleE binaryProbe := bit_in_middle binary_probe_member

end GraphCounts.Padding
