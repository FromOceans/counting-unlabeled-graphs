import GraphCounts.Interpolation

/-! The first nonadaptive reduction. All oracle access is through a finite
answer vector. The conclusion is equality to the actual permutation sum. -/
namespace GraphCounts
open Finset

theorem scale_normalized (n d : ℕ) :
    normalized n d * 2^(n.choose 2) = weight n d * 2^(n*d) := by
  unfold normalized weight
  rw [sum_mul,sum_mul]
  apply sum_congr rfl
  intro p hp
  have hd := (mem_filter.mp hp).2
  have hl : n.choose 2 ≤ E p + n*d := by
    by_cases hz : n = 0
    · simp [hz]
    · have := (estimates n (by omega)).low p
      rw [hd,cut] at this
      omega
  unfold normWeight
  rw [hd,← Nat.pow_add,← Nat.pow_add,Nat.sub_add_cancel hl]

theorem normalized_zero (n : ℕ) : normalized n 0 = a 0 := by
  have h : normalized n 0 = normalized 0 0 := by simp [expansion,binEval]
  have h0 := scale_normalized 0 0
  have g := grouped 0
  simp at g h0
  exact h.trans (h0.trans g.symm)

theorem sample_normalized {n d : ℕ} (hd : 1 ≤ d)
    (hn : 64*(d+1)^2 ≤ n) (hu : n ≤ 64*(d+1)^2 + 2*d) :
    (n.factorial * a n / 2 ^ cut n d) % 2^n = normalized n d := by
  rw [read_layer hd hn hu]
  have hk : n*d ≤ n.choose 2 := by
    have h := Nat.mul_le_mul_left n (show 2*d+1 ≤ n by nlinarith)
    nlinarith [two_choose n]
  apply sum_congr rfl
  intro p hp
  unfold normWeight cut
  rw [(mem_filter.mp hp).2]
  congr 1
  omega

/-- For d = 0 the only query is a(0). -/
def start (d : ℕ) := if d = 0 then 0 else 64*(d+1)^2
def query (d : ℕ) (j : Fin (2*d+1)) := start d + j.val

def samples (d : ℕ) (answers : Fin (2*d+1) → ℕ) : ℕ → ℕ :=
  cacheRow (2*d+1) fun j =>
    if hj : j < 2*d+1 then
      let n := start d + j
      let v := answers ⟨j,hj⟩
      if d = 0 then v else (n.factorial * v / 2 ^ cut n d) % 2^n
    else 0

def recoverWeight (n d : ℕ) (answers : Fin (2*d+1) → ℕ) : ℕ :=
  let P := fastEval (interpolate (start d) (2*d) (samples d answers)) (2*d) n
  P * 2^(n.choose 2) / 2^(n*d)

theorem samples_eq (d : ℕ) (answers : Fin (2*d+1) → ℕ)
    (ha : ∀ j, answers j = a (query d j)) (j : ℕ) (hj : j ≤ 2*d) :
    samples d answers j = binEval (coeff d) (2*d) (start d + j) := by
  rw [← expansion, samples,cacheRow_eq _ (by omega),dif_pos (show j < 2*d+1 by omega)]
  simp only [ha,query]
  by_cases hz : d = 0
  · subst d
    have : j = 0 := by omega
    simp [this,start,normalized_zero]
  · rw [if_neg hz]
    apply sample_normalized (by omega)
    · simp [start,hz]
    · simpa [start,hz] using hj

theorem recoverWeight_correct (n d : ℕ) (answers : Fin (2*d+1) → ℕ)
    (ha : ∀ j, answers j = a (query d j)) :
    recoverWeight n d answers = weight n d := by
  simp only [recoverWeight,fastEval_eq]
  rw [evaluate_samples (samples_eq d answers ha),← expansion,scale_normalized,
    Nat.mul_div_cancel _ (by positivity)]

noncomputable def cycles {n : ℕ} (p : PermN n) :=
  Nat.card (Quotient (Relation.EqvGen.setoid (fun x y : Fin n => p x = y)))

noncomputable def A (n c : ℕ) :=
  ∑ p ∈ (univ : Finset (PermN n)).filter (fun p => cycles p = c), 2^E p

theorem cycles_le {n : ℕ} (p : PermN n) : cycles p ≤ n := by
  unfold cycles
  have h := Nat.card_le_card_of_surjective
    (Quotient.mk (Relation.EqvGen.setoid (fun x y : Fin n => p x = y))) Quotient.mk_surjective
  simpa using h

/-- Lemma 3, as a finite oracle identity for actual cycle counts. -/
theorem recoverA_correct (n c : ℕ) (hc : c ≤ n)
    (answers : Fin (2*(n-c)+1) → ℕ) (ha : ∀ j, answers j = a (query (n-c) j)) :
    recoverWeight n (n-c) answers = A n c := by
  rw [recoverWeight_correct _ _ _ ha]
  unfold weight stratum A
  apply sum_congr _ (fun _ _ => rfl)
  ext p
  have := cycles_le p
  simp only [mem_filter,mem_univ,true_and]
  change n - cycles p = n - c ↔ cycles p = c
  omega

theorem query_bound (n c : ℕ) (j : Fin (2*(n-c)+1)) :
    query (n-c) j ≤ 64*(n+1)^2 + 2*n := by
  have h := j.isLt
  unfold query start
  split
  · omega
  · have := Nat.pow_le_pow_left (show n-c+1 ≤ n+1 by omega) 2
    omega

end GraphCounts
