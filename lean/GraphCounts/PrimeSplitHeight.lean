import GraphCounts.PrimeSplitBuild

/-! Binary search for the next prime, followed by division of the
remaining word. Height counts vertices including the terminal leaf. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


variable {S g p d H : ℕ} {T : Finset ℕ}

theorem build_interval (v : 0 < g) (h : ∀ i ∈ T, Under S g d i)
    (one : ∀ (j : ℕ) (U : Finset ℕ), U ⊆ T → U.Nonempty →
      (∀ i ∈ U, (word (i/g)).headD 0 = j) → Built S U H)
    (a b : ℕ) (e : T.Nonempty)
    (r : ∀ i ∈ T, a ≤ (word (i/g)).headD 0 ∧ (word (i/g)).headD 0 < a + 2^b) :
    Built S T (H+b) := by
  induction b generalizing a T with
  | zero =>
    apply one a T (Subset.refl _) e
    intro i hi
    have := r i hi
    rw [pow_zero] at this
    omega
  | succ b ih =>
    rw [← Nat.add_assoc]
    apply built_split (p := a + 2^b) v (by positivity) e h
    · intro U sub ne hi
      apply ih (fun i w => h i (sub w))
        (fun j V t => one j V (t.trans sub)) (a+2^b) ne
      intro i w
      have q := (r i (sub w)).2
      rw [pow_succ] at q
      exact ⟨hi i w,by omega⟩
    · intro U sub ne lo
      apply ih (fun i w => h i (sub w))
        (fun j V t => one j V (t.trans sub)) a ne
      exact fun i w => ⟨(r i (sub w)).1,lo i w⟩

theorem under_next {i : ℕ} (v : 0 < p) (h : Under S g (d+1) i)
    (w : (word (i/g)).headD 0 = p) : Under S (g*p) d i := by
  obtain ⟨a,b,c,f⟩ := h
  have y := leading_factor c
  rw [w] at y
  obtain ⟨q,z⟩ := y.resolve_left (by omega)
  refine ⟨a,?_,?_,?_⟩
  · simpa only [Nat.mul_div_cancel' b] using Nat.mul_dvd_mul_left g z
  · rw [← Nat.div_div_eq_div_mul]
    exact Nat.div_pos (Nat.le_of_dvd c z) v
  · rw [← Nat.div_div_eq_div_mul,Nat.div_lt_iff_lt_mul v]
    rw [pow_succ] at f
    exact f.trans_le (Nat.mul_le_mul_left _ q.two_le)

theorem build_under (v : 0 < g) (e : T.Nonempty) (h : ∀ i ∈ T, Under S g d i) :
    Built S T (d*(S.size+1)) := by
  induction d generalizing g T with
  | zero =>
    obtain ⟨i,w⟩ := e
    obtain ⟨_,_,a,b⟩ := h i w
    rw [pow_zero] at b
    omega
  | succ d ih =>
    rw [Nat.succ_mul,← Nat.add_assoc, Nat.add_right_comm]
    apply build_interval v h _ 0 S.size e
    · intro i w
      obtain ⟨a,_,c,_⟩ := h i w
      refine ⟨Nat.zero_le _,?_⟩
      rw [zero_add]
      rcases leading_factor c with z|⟨_,z⟩
      · rw [z]; positivity
      · exact ((Nat.le_of_dvd c z).trans ((Nat.div_le_self i g).trans a)).trans_lt
          (Nat.lt_size_self S)
    · intro j U sub ne hj
      by_cases y : j = 0
      · have same (i) (w : i ∈ U) : i = g := by
          obtain ⟨_,b,c,_⟩ := h i (sub w)
          have s : i/g = 1 := by
            have f := hj i w
            by_contra l
            have := first_large (show 1 < i/g by omega)
            omega
          have := Nat.mul_div_cancel' b
          rwa [s,mul_one,eq_comm] at this
        obtain ⟨i,w⟩ := ne
        have a := (h i (sub w)).1
        have t := same i w
        refine ⟨.tip g,⟨v,by omega⟩,by simp [labels],?_,by simp [levels]⟩
        intro k
        simp only [labels,List.mem_singleton]
        exact ⟨fun z => (show i = k by omega) ▸ w, same k⟩
      · have a : 0 < j := by omega
        exact built_mono (ih (Nat.mul_pos v a) ne
          (fun i w => under_next a (h i (sub w)) (hj i w))) (Nat.le_succ _)

end
end GraphCounts.BitLayer.OnePass.Cut
