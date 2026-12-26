import GraphCounts.TriangleOptimal

/-! Use the triangular schedule on the actual scaled graph counts.
Orders not assigned a ticket need not be read. -/
namespace GraphCounts.BitLayer.Triangle
open Finset
open Taper (col evaluate)

def index (N : ℕ) :=
  ∑ d ∈ range (N+1), if baseOrder d ≤ N ∧ N < baseOrder (d+1) then
    cut N d + (skip d + (N/stride d - page d)) else 0

noncomputable def query (N : ℕ) := bit (N.factorial * GraphCounts.a N) (index N)

theorem index_eq {d i h : ℕ} (a : i < d) (u : h < top d i) :
    index (sample d i h) = cut (sample d i h) d + (skip d+h) := by
  have e := interval a u
  have l := (base_mono.id_le d).trans e.1
  unfold index
  rw [sum_eq_single_of_mem d (mem_range.mpr (Nat.lt_succ_of_le l))]
  · rw [if_pos e,sample,Nat.add_mul_div_right _ _ (show 0 < stride d from Nat.two_pow_pos _),
      Nat.div_eq_of_lt (col_lt a),zero_add,Nat.add_sub_cancel_left]
  · intro j _ ne
    apply if_neg
    rintro ⟨v,w⟩
    rcases lt_or_gt_of_ne ne with b|b
    · exact (not_lt_of_ge ((base_mono.monotone b).trans e.1)) w
    · exact (not_lt_of_ge ((base_mono.monotone b).trans v)) e.2

noncomputable def graphRow (d i : ℕ) := Short.reduced d (col d i)

theorem scale {d : ℕ} (b : 1 ≤ d) (N : ℕ) :
    normalized N d = 2^skip d * evaluate d N (graphRow d) := by
  rw [← Short.eval_eq,Factored.split_eval b,evaluate,← Nat.choose_eq_fast_choose]
  rfl

theorem graph_agrees (d : ℕ) : Agrees d (graphRow d) query := by
  intro i b h v
  obtain ⟨l,u⟩ := limits b v.2
  let N := sample d i h
  have g : skip d+h < N := by
    have := top_bound b
    have := v.2
    unfold N skip
    nlinarith [two_choose (d+1)]
  have e := low_bit (N.factorial * GraphCounts.a N / 2^cut N d) g
  rw [sample_wide (by omega) l u,scale (by omega)] at e
  rw [query,index_eq b v.2]
  unfold bit at e ⊢
  rw [pow_add 2 (skip d),Nat.mul_div_mul_left _ _ (Nat.two_pow_pos _),
    Nat.div_div_eq_div_mul,← pow_add,← pow_add] at e
  exact e.symm

def required (n N : ℕ) := ∃ q : Ticket (n+1), N = order q

theorem required_lt {n N : ℕ} (u : required n N) : N < baseOrder (n+1) := by
  obtain ⟨q,rfl⟩ := u
  exact (interval q.2.1.isLt (valid q).2).2.trans_le (base_mono.monotone q.1.isLt)

theorem required_count (n : ℕ) :
    (univ.image (order (m := n+1))).card = total (n+1) := by
  rw [card_image_of_injective _ (order_inj _),card_univ,ticket_card]

theorem agree_on {d n : ℕ} {o : ℕ → ℕ} (a : d ≤ n)
    (g : ∀ N, required n N → o N = query N) : Agrees d (graphRow d) o := by
  intro i b h v
  have k : h - Taper.zeros d i < width d i := by unfold width; unfold active at v; omega
  apply Eq.trans _ (graph_agrees d i b h v)
  apply g
  let q : Ticket (n+1) := ⟨⟨d,Nat.lt_succ_of_le a⟩,⟨i,b⟩,⟨_,k⟩⟩
  have w : level q = h := Nat.add_sub_of_le v.1
  exact ⟨q,by rw [order,w]⟩

def rowValue (o : ℕ → ℕ) (n d : ℕ) :=
  if d = 0 then 1 else 2^skip d * evaluate d n (atIdx (row d o))

def decode (o : ℕ → ℕ) (n : ℕ) :=
  (∑ d ∈ range (n+1), rowValue o n d * 2^(n.choose 2) / 2^(n*d)) / n.factorial

theorem layer_ok {o : ℕ → ℕ} {n d : ℕ} (h : ∀ N, required n N → o N = query N)
    (a : d ≤ n) : rowValue o n d = normalized n d := by
  by_cases u : d = 0
  · subst d
    rw [rowValue,if_pos rfl,normalized_zero]
    have lo := count_lower 0
    have hi := count_upper 0
    simp at lo hi
    omega
  rw [rowValue,if_neg u,scale (by omega),evaluate,evaluate]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [row_ok (v := graphRow d) (fits_graph d) (agree_on a h) (mem_range.mp hi)]

theorem decode_ok {o : ℕ → ℕ} {n : ℕ} (h : ∀ N, required n N → o N = query N) :
    decode o n = a n := by
  have e : (∑ d ∈ range (n+1), rowValue o n d * 2^(n.choose 2) / 2^(n*d)) =
      n.factorial * a n := by
    rw [grouped]
    apply sum_congr rfl
    intro d hd
    rw [layer_ok h (Nat.le_of_lt_succ (mem_range.mp hd)),scale_normalized,
      Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  rw [decode,e,Nat.mul_div_cancel_left _ (Nat.factorial_pos _)]

def fromPrefix (n : ℕ) (v : Fin (baseOrder (n+1)) → Bool) :=
  decode (fun N => if h : N < baseOrder (n+1) then (v ⟨N,h⟩).toNat else 0) n

theorem triangle_recovery (n : ℕ) (v : Fin (baseOrder (n+1)) → Bool)
    (h : ∀ i, required n i.val → (v i).toNat = query i.val) :
    fromPrefix n v = a n := by
  apply decode_ok
  intro N u
  rw [dif_pos (required_lt u)]
  exact h _ u

end GraphCounts.BitLayer.Triangle
