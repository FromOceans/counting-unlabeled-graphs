import GraphCounts.ClassSize

/-! Elementary periodic sums for Burnside averaging. -/
namespace GraphCounts
open Finset Decode

def pulse (a k : ℕ) := if a ∣ k then a else 0

def traceCycles (L : List ℕ) (k : ℕ) := (L.map (fun x => pulse x k)).sum

theorem periodic_sum {a M : ℕ} (ha : 0 < a) (hm : a ∣ M) :
    ∑ k ∈ range M, pulse a k = M := by
  obtain ⟨m,rfl⟩ := hm
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,sum_range_add,ih]
    congr 1
    rw [sum_eq_single_of_mem 0 (mem_range.mpr ha)]
    · simp [pulse]
    · intro i hi hn
      have h : ¬a ∣ a*m+i := by
        intro hd
        exact hn (Nat.eq_zero_of_dvd_of_lt ((Nat.dvd_add_iff_right (dvd_mul_right a m)).mpr hd)
          (mem_range.mp hi))
      exact if_neg h

theorem pulse_pair (a b k : ℕ) :
    pulse a k * pulse b k = Nat.gcd a b * pulse (Nat.lcm a b) k := by
  unfold pulse
  simp only [Nat.lcm_dvd_iff]
  by_cases ha : a ∣ k <;> by_cases hb : b ∣ k <;> simp [ha,hb,Nat.gcd_mul_lcm]

theorem sum_pair {a b M : ℕ} (ha : 0 < a) (hb : 0 < b) (hm : a ∣ M) (hn : b ∣ M) :
    ∑ k ∈ range M, pulse a k * pulse b k = Nat.gcd a b * M := by
  simp only [pulse_pair, ← mul_sum, periodic_sum (Nat.lcm_pos ha hb) (Nat.lcm_dvd hm hn)]

theorem sum_stride {a b M : ℕ} (ha : 0 < a) (hb : 0 < b) (hm : a ∣ M) :
    ∑ k ∈ range M, pulse a (b*k) = Nat.gcd b a * M := by
  obtain ⟨r,hr⟩ := Nat.dvd_lcm_left b a
  have hrp : 0 < r := Nat.pos_of_ne_zero (by
    intro h; rw [h,mul_zero] at hr; exact (Nat.lcm_pos hb ha).ne hr.symm)
  have he : Nat.gcd b a * r = a := by
    apply Nat.mul_left_cancel hb
    rw [mul_left_comm,← hr,Nat.gcd_mul_lcm]
  have hd : r ∣ M := dvd_trans (show r ∣ a from ⟨Nat.gcd b a,by rw [mul_comm,he]⟩) hm
  have hu (k : ℕ) : pulse a (b*k) = Nat.gcd b a * pulse r k := by
    have hi : a ∣ b*k ↔ r ∣ k := by
      rw [← @Nat.mul_dvd_mul_iff_left b r k hb,← hr,Nat.lcm_dvd_iff]
      simp
    simp only [pulse,hi]
    split <;> simp [he]
  simp only [hu,← mul_sum,periodic_sum hrp hd]

def Periodic (M : ℕ) (L : List ℕ) := ∀ x ∈ L, 0 < x ∧ x ∣ M

theorem trace_stride {M b : ℕ} {L : List ℕ} (hl : Periodic M L) (hb : 0 < b) :
    ∑ k ∈ range M, traceCycles L (b*k) = F b L * M := by
  induction L with
  | nil => simp [traceCycles,F]
  | cons x L ih =>
    obtain ⟨⟨hx,hd⟩,ht⟩ := List.forall_mem_cons.mp hl
    have step (k) : traceCycles (x::L) k = pulse x k + traceCycles L k := rfl
    simp only [step,sum_add_distrib,sum_stride hx hb hd,ih ht]
    change _ = (Nat.gcd b x + F b L)*M
    rw [add_mul]

theorem trace_row {M x : ℕ} {R : List ℕ} (hr : Periodic M R) (hx : 0 < x) (hd : x ∣ M) :
    ∑ k ∈ range M, pulse x k * traceCycles R k = F x R * M := by
  induction R with
  | nil => simp [traceCycles,F]
  | cons y R ih =>
    obtain ⟨⟨hy,hd'⟩,ht⟩ := List.forall_mem_cons.mp hr
    have step (k) : traceCycles (y::R) k = pulse y k + traceCycles R k := rfl
    simp only [step,mul_add,sum_add_distrib,sum_pair hx hy hd hd',ih ht]
    change _ = (Nat.gcd x y + F x R)*M
    rw [add_mul]

theorem trace_product {M : ℕ} {L R : List ℕ} (hl : Periodic M L) (hr : Periodic M R) :
    ∑ k ∈ range M, traceCycles L k * traceCycles R k = G L R * M := by
  induction L with
  | nil => simp [traceCycles,G]
  | cons x L ih =>
    obtain ⟨⟨hx,hd⟩,ht⟩ := List.forall_mem_cons.mp hl
    have step (k) : traceCycles (x::L) k = pulse x k + traceCycles L k := rfl
    simp only [step,add_mul,sum_add_distrib,trace_row hr hx hd,ih ht]
    change _ = (F x R + G L R)*M
    rw [add_mul]

end GraphCounts
