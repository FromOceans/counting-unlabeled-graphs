import GraphCounts.ExtremalTickets

/-! Sharp finite observation count for the independent table in the
new windows. Empty intersections contribute a single choice, zero. -/
namespace GraphCounts.BitLayer.Extremal
open Finset
open Triangle (top sample active source agrees_source)
open Taper (evaluate)

abbrev Row (d : ℕ) := (i : Fin d) → Fin (2^width d i.val)
abbrev Family (m : ℕ) := (d : Fin m) → Row d.val

def unpack {d : ℕ} (x : Row d) (i : ℕ) :=
  if h : i < d then 2^lo d i * (x ⟨i,h⟩).val else 0

theorem unpack_inj {d : ℕ} {x y : Row d} (e : ∀ i < d, unpack x i = unpack y i) : x = y := by
  funext i
  have u := e i i.isLt
  rw [unpack,unpack,dif_pos i.isLt,dif_pos i.isLt] at u
  exact Fin.ext (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) u)

theorem row_card (d : ℕ) : Fintype.card (Row d) = 2^bits d := by
  unfold Row
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  rw [prod_pow_eq_pow_sum,Fin.sum_univ_eq_sum_range (width d)]
  rfl

theorem tables_card (m : ℕ) : Fintype.card (Family m) = 2^total m := by
  unfold Family
  rw [Fintype.card_pi]
  simp only [row_card]
  rw [prod_pow_eq_pow_sum,Fin.sum_univ_eq_sum_range bits]
  rfl

/-- Any exact protocol recovering every allowed table has injective
padded transcripts. This also applies to adaptive binary questions. -/
theorem lower {m q : ℕ} (answers : Family m → Fin q → Bool)
    (inj : Function.Injective answers) : total m ≤ q := by
  have v := Fintype.card_le_of_injective answers inj
  rw [tables_card,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at v
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp v

theorem fits {d i : ℕ} (x : Row d) (b : i < d) :
    2^lo d i ∣ unpack x i ∧ unpack x i < 2^hi d i := by
  rw [unpack,dif_pos b]
  refine ⟨dvd_mul_right _ _,?_⟩
  have g := (x ⟨i,b⟩).isLt
  change (x ⟨i,b⟩).val < 2^width d i at g
  have aux (a z h : ℕ) (u : a < 2^(h-z)) : 2^z*a < 2^h := by
    by_cases e : z ≤ h
    · have t := Nat.mul_lt_mul_of_pos_left u (Nat.two_pow_pos z)
      rwa [← pow_add,Nat.add_sub_of_le e] at t
    · rw [Nat.sub_eq_zero_of_le (le_of_not_ge e),pow_zero] at u
      rw [show a = 0 by omega,mul_zero]
      exact Nat.two_pow_pos _
  exact aux _ _ _ g

theorem old_fits {d : ℕ} (x : Row d) : Triangle.Fits d (unpack x) := by
  intro i b
  obtain ⟨l,r⟩ := fits x b
  exact ⟨dvd_trans (Nat.pow_dvd_pow _ (le_max_left _ _)) l,
    r.trans_le (Nat.pow_le_pow_right (by decide) (min_le_left _ _))⟩

theorem match_row {d : ℕ} (x : Row d) (o : ℕ → ℕ)
    (g : ∀ i < d, ∀ h, lo d i ≤ h → h < hi d i →
      o (sample d i h) = bit (evaluate d (sample d i h) (unpack x)) h) :
    Matches (trim minExponent cap) d (unpack x) o := by
  intro i b h u
  rw [trim]
  by_cases v : minExponent d (i+1) ≤ h ∧ h < cap d (i+1)
  · rw [if_pos v]
    exact g i b h (max_le u.1 v.1) (lt_min u.2 v.2)
  · rw [if_neg v]
    change 0 = bit (unpack x i) h
    obtain ⟨l,r⟩ := fits x b
    by_cases j : h < lo d i
    · have q := dvd_trans (Nat.pow_dvd_pow 2 (show h+1 ≤ lo d i from j)) l
      rw [← low_bit _ (Nat.lt_succ_self _),Nat.mod_eq_zero_of_dvd q]
      simp [bit]
    · have q : hi d i ≤ h := by unfold hi; unfold lo at j; omega
      rw [bit,Nat.div_eq_of_lt (r.trans_le (Nat.pow_le_pow_right (by decide) q))]

variable {m : ℕ}

def observe (x : Family m) (q : Ticket m) : Bool :=
  decide (bit (evaluate q.1.val (order q) (unpack (x q.1))) (level q) = 1)

theorem observe_inj (m : ℕ) : Function.Injective (observe (m := m)) := by
  intro x y e
  funext d
  let o := source d (unpack (x d))
  let M := trim minExponent cap
  have a : Matches M d (unpack (x d)) o := by
    apply match_row
    intro i b h l r
    exact agrees_source _ _ i b h
      ⟨(le_max_left _ _).trans l,r.trans_le (min_le_left _ _)⟩
  have t : Matches M d (unpack (y d)) o := by
    apply match_row
    intro i b h l r
    rw [show o (sample d i h) = _ from agrees_source d (unpack (x d)) i b h
      ⟨(le_max_left _ _).trans l,r.trans_le (min_le_left _ _)⟩]
    have k : h - lo d i < width d i := by unfold width; omega
    let q : Ticket m := ⟨d,⟨i,b⟩,⟨_,k⟩⟩
    have w : level q = h := Nat.add_sub_of_le l
    have z := congrFun e q
    simp only [observe,order,w,decide_eq_decide] at z
    change (bit (evaluate d (sample d i h) (unpack (x d))) h = 1 ↔
      bit (evaluate d (sample d i h) (unpack (y d))) h = 1) at z
    unfold bit at z ⊢
    omega
  apply unpack_inj
  intro i b
  exact (row_ok M (old_fits _) a b).symm.trans (row_ok M (old_fits _) t b)

theorem optimal (m : ℕ) :
    Function.Injective (order (m := m)) ∧ Function.Injective (observe (m := m)) ∧
    ∀ q, ∀ f : Family m → Fin q → Bool, Function.Injective f → Fintype.card (Ticket m) ≤ q := by
  refine ⟨order_inj m,observe_inj m,?_⟩
  rw [ticket_card]
  exact fun _ => lower

end GraphCounts.BitLayer.Extremal
