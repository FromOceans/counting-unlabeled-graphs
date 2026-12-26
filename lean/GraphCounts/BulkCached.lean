import GraphCounts.BulkMemo

namespace GraphCounts.BitLayer.BulkDP
open Finset Decode Excess

theorem impossible {I : List ℕ} (lo : ∀ i ∈ I, 2 ≤ i)
    {s k : ℕ} (e : s < 2*k) (B : ℕ) (G : List ℕ) :
    solve I s k B G = 0 := by
  induction I generalizing s k B G with
  | nil => rw [solve,if_neg (by omega)]
  | cons i I ih =>
    obtain ⟨hi,t⟩ := List.forall_mem_cons.mp lo
    rw [solve]
    apply sum_eq_zero
    intro b hb
    dsimp only
    split
    · next p =>
      have l := mem_range.mp hb
      have u := Nat.mul_le_mul_right (k-b) hi
      rw [ih t (by omega),mul_zero]
    · rfl

def cachedSolve : List ℕ → ℕ → ℕ → ℕ → List ℕ → Job
  | [],s,k,_,_ => fun M => (if s = 0 ∧ k = 0 then 1 else 0,M)
  | i::I,s,k,B,G =>
    memoize (i::I,s,k,B,G) (series (fun b M =>
      let r := k-b
      if i*r ≤ s ∧ r*off i ≤ B then
        if 2*b ≤ s-i*r then
          let p := cachedSolve I (s-i*r) b (B-r*off i) (jump i r I G.tail) M
          (factor s i r * 2^(U i r + r*G.headD 0) * p.1,p.2)
        else (0,M)
      else (0,M)) (k+1))

theorem cachedSolve_ok {I : List ℕ} (lo : ∀ i ∈ I, 2 ≤ i) (s k B : ℕ) (G : List ℕ) :
    Gives (cachedSolve I s k B G) (solve I s k B G) := by
  induction I generalizing s k B G with
  | nil =>
    intro M e
    rw [cachedSolve,solve]
    exact ⟨rfl,e⟩
  | cons i I ih =>
    rw [cachedSolve]
    apply memoize_ok (i::I,s,k,B,G)
    change Gives _ (solve (i::I) s k B G)
    rw [solve]
    apply series_ok
    intro b M e
    dsimp only
    split
    · have t := (List.forall_mem_cons.mp lo).2
      split
      · have h := ih t (s-i*(k-b)) b (B-(k-b)*off i) (jump i (k-b) I G.tail) M e
        exact ⟨congrArg (_ * ·) h.1,h.2⟩
      · next a =>
        rw [impossible t (lt_of_not_ge a),mul_zero]
        exact ⟨rfl,e⟩
    · exact ⟨rfl,e⟩

def subtotal (I : List ℕ) (d k B : ℕ) :=
  (cachedSolve I (d+k) k B (I.map (fun _ => 0)) ∅).1 / 2^k.choose 2

theorem subtotal_eq {I : List ℕ} {B : ℕ} (m : Menu B I) (d k : ℕ) :
    subtotal I d k B = bulk d k B := by
  rw [subtotal,((cachedSolve_ok m.lower _ _ _ _) _ fresh).1,
    solve_ok m.unique m.lower _ _ _ (fun _ => 0),← correspondence m,Nat.mul_div_cancel _ (Nat.two_pow_pos _)]

end GraphCounts.BitLayer.BulkDP
