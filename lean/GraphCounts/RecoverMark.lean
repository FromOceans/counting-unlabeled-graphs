import GraphCounts.Window

/-! One specified length, using only a predetermined finite vector of graph counts. -/
namespace GraphCounts.Mark
open Finset Decode

theorem read_Q {N C d S B H δ t h : ℕ} (w : Window N C d S B H δ t) (hh : h ≤ H) :
    readBlock H h C (scale C d S B H * A N C) (divisor N C d) = Q N C d S B h C :=
  readBlock_correct hh (fun k _ => Q_fits w k) (scaled_decomposition w.pos w.le w.capacity)
    (small_tail_bound w) (large_tail_bound w)

namespace Plan
variable {p : Plan}

def sample (p : Plan) (v : Fin (p.B+1) → ℕ) (h j : ℕ) :=
  if hj : j < p.B+1 then
    readBlock p.H h (p.C j)
      (scale (p.C j) p.d p.S p.B p.H * v ⟨j,hj⟩) (divisor (p.N j) (p.C j) p.d)
  else 0

def recoverT (p : Plan) (v : Fin (p.B+1) → ℕ) (b h : ℕ) :=
  interpolate p.x p.B (sample p v h) b /
    multiplier p.d p.S p.B (sizeAt p.n p.c p.d) h b

theorem sample_correct (g : Good p) (v : Fin (p.B+1) → ℕ)
    (hv : ∀ j, v j = A (p.N j) (p.C j)) {h : ℕ} (hh : h ≤ p.H) (j : ℕ) (hj : j ≤ p.B) :
    sample p v h j = binEval (coef (p.N 0) (p.C 0) p.d p.S p.B h) p.B (p.x+j) := by
  rw [sample,dif_pos (show j < p.B+1 by omega),hv,read_Q (g.window j hj) hh]
  unfold Q binEval
  apply sum_congr rfl
  intro b hb
  have ht : b ≤ p.B := by have := mem_range.mp hb; omega
  have he : p.N j + p.d*p.C 0 = p.N 0 + p.d*p.C j := by
    have := g.diagonal j; have := g.diagonal 0; omega
  rw [coef_diagonal (ht.trans (g.BC j)) (ht.trans (g.BC 0)) he]
  rfl

theorem recoverT_correct (g : Good p) (v : Fin (p.B+1) → ℕ)
    (hv : ∀ j, v j = A (p.N j) (p.C j)) {b h : ℕ} (hb : b ≤ p.c) (hh : h ≤ p.H) :
    recoverT p v b h = T p.n p.c p.d b h := by
  have hb' := hb.trans g.cB
  have hc := hb'.trans (g.BC 0)
  have hs : sizeAt p.n p.c p.d b ≤ p.S := by
    rw [size_diagonal hb hc (g.diagonal 0)]
    exact (g.window 0 (Nat.zero_le _)).capacity b hb'
  rw [recoverT,interpolate_correct (sample_correct g v hv hh) b hb',
      ← coef_diagonal hb hc (g.diagonal 0),coef,Nat.mul_div_cancel_left _ (multiplier_pos g.pos hs)]

abbrev Answers (p : Plan) :=
  (j : Fin (p.B+1)) → Fin (2*(p.N j-p.C j)+1) → ℕ

def oracleIndex (p : Plan) (j : Fin (p.B+1)) (k : Fin (2*(p.N j-p.C j)+1)) :=
  query (p.N j-p.C j) k

def fromGraphs (p : Plan) (v : p.Answers) (b h : ℕ) :=
  let vals := fun j : Fin (p.B+1) => recoverWeight (p.N j) (p.N j-p.C j) (v j)
  p.n.factorial * 2^U p.d p.c * recoverT p vals b h / den p.n p.c p.d b h

theorem fromGraphs_correct (g : Good p) (v : p.Answers)
    (hv : ∀ j k, v j k = a (p.oracleIndex j k)) {b h : ℕ} (hb : b ≤ p.c) (hh : h ≤ p.H) :
    fromGraphs p v b h = contribution p.n p.c p.d b h := by
  let vals := fun j : Fin (p.B+1) => recoverWeight (p.N j) (p.N j-p.C j) (v j)
  have ha (j : Fin (p.B+1)) : vals j = A (p.N j) (p.C j) :=
    recoverA_correct _ _ (g.feasible j) (v j) (hv j)
  change p.n.factorial * 2^U p.d p.c * recoverT p vals b h / den p.n p.c p.d b h = _
  rw [recoverT_correct g vals ha hb hh,← transport _ _ _ _ _ g.pos hb,
    Nat.mul_div_cancel _ (den_pos _ _ _ _ _ g.pos)]

end Plan
end GraphCounts.Mark
