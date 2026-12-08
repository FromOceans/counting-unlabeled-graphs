import GraphCounts.RowSoundness

/-! Exact characterization by the strict mass test and segment scores. -/
namespace GraphCounts.Decode.Row
open Finset
variable {α β : Type} [Fintype α] [Nonempty α] {p : ℕ × α → ℕ}
variable {lo : ℕ → ℕ} {D : ℕ}

omit [Fintype α] [Nonempty α] in
theorem encoded_mass (w : Narrow p lo D) (L : Finset β) (S : Finset ℕ)
    (size : β → ℕ) (x : β → ℕ → α) (enc : ∀ b ∈ L, size b = code p S (x b))
    (width : 2*S.card*(L.card+1) < D) :
    ∑ b ∈ L, size b < (L.card+1)*floorProduct lo S := by
  have hd : 0 < D := by omega
  have hk : 2*S.card ≤ D := by nlinarith
  have hp : 0 < floorProduct lo S := prod_pos fun j _ => hd.trans_le (w.large j)
  apply Nat.lt_of_mul_lt_mul_left (a := D)
  rw [mul_sum]
  calc
    _ ≤ ∑ _b ∈ L, (D+2*S.card)*floorProduct lo S := by
      apply sum_le_sum
      intro b hb
      rw [enc b hb]
      exact product_estimate w S _ hd hk
    _ < _ := by
      rw [sum_const,smul_eq_mul,← mul_assoc,← mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right (by nlinarith) hp

theorem row_tests_iff (pr : ∀ z, (p z).Prime) (inj : Function.Injective p)
    (L : Finset β) (S : Finset ℕ) (size : β → ℕ) (hi : ℕ → ℕ)
    (w : Narrow p lo D) {B : ℕ} (hb : 1 < B)
    (pos : ∀ b ∈ L, 0 < size b)
    (scale : ∀ j ∈ S, B^(2^j) ≤ lo j ∧ lo j ≤ 2*B^(2^j))
    (large : (L.card+1)*2^S.card ≤ B)
    (width : 2*S.card*(L.card+1) < D)
    (upper : ∀ j ∈ S, ∀ a, p (j,a) ≤ hi j)
    (gap : ∀ j ∈ S, L.card * (hi j - lo j) < lo j - 1) :
    ((∑ b ∈ L, size b < (L.card+1)*floorProduct lo S) ∧
      ∀ j ∈ S, L.card * (lo j - 1) ≤ measured p L size j ∧
        measured p L size j ≤ L.card * (hi j - 1)) ↔
      ∃ x : β → ℕ → α, ∀ b ∈ L, size b = code p S (x b) := by
  classical
  constructor
  · rintro ⟨mass,test⟩
    obtain ⟨x,hx⟩ := rows_of_scores p pr inj L S size lo hi hb pos
      (fun j hj => (scale j hj).1) (fun j hj a => ⟨w.lower j a,upper j hj a⟩)
      gap test (mass_cap S lo large (fun j hj => (scale j hj).2) mass) mass
    exact ⟨x,fun b h => (hx b h).1⟩
  · rintro ⟨x,hx⟩
    refine ⟨encoded_mass w L S size x hx width,?_⟩
    intro j hj
    have hp : ∀ a ∈ univ, (segment p j a).Prime := fun a _ => pr (j,a)
    unfold measured
    rw [gcd_event L univ _ _ hp,card_univ,Nat.add_sub_cancel_left]
    have hg := gap j hj
    have he := (w.lower j (Classical.arbitrary α)).trans (upper j hj _)
    apply (event_iff L univ _ _ hp (lo := lo j - 1) (hi := hi j - 1)
      (fun a _ => ⟨Nat.sub_le_sub_right (w.lower j a) _,Nat.sub_le_sub_right (upper j hj a) _⟩)
      (by omega) (by rw [show hi j - 1 - (lo j - 1) = hi j - lo j by omega]; exact hg)).mpr
    have one (b) (h : b ∈ L) : hitsAt univ size (segment p j) b = {x b j} := by
      ext a
      simp only [hitsAt,mem_filter,mem_univ,true_and,segment,hx b h,
        divides_code p pr inj,hj,mem_singleton]
      exact eq_comm
    simpa using sum_congr (s₁ := L) (s₂ := L) rfl
      (f := fun b => (hitsAt univ size (segment p j) b).card) (g := fun _ => 1)
      (fun b h => by simp [one b h])

end GraphCounts.Decode.Row
