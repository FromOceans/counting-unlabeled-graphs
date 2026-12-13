import GraphCounts.JointTrace

/-! Instantiate the recursive bounds at the actual histogram roots. The same
polynomial in the unary input length works for all targets and all branches. -/
namespace GraphCounts.Decode
open Finset Mark Mark.Joint
variable {k : ℕ} (n : Fin k → ℕ)

abbrev marks := planMarks k (tagsFor n)
abbrev HistogramIndex := Index (marks n) (planSize n)
abbrev Cycles := Fin (planSize n+1)

def root (j : Cycles n) (i : HistogramIndex n) : Call :=
  let t := stretchFactor (planSize n)
  ⟨dilate t (marks n),t*planSize n,j.val,multAt t (multiplicities i),sumAt t (sums i)⟩

def localOracle (v : ↥(tupleQueries n) → ℕ) (j : Cycles n) (b : ℕ) : ℕ :=
  if h : b ∈ queries (dilate (stretchFactor (planSize n)) (marks n))
      (stretchFactor (planSize n)*planSize n) j.val then v ⟨b,query_mem j ⟨b,h⟩⟩ else 0

theorem root_valid (v : ↥(tupleQueries n) → ℕ) (hv : ∀ b, v b = a b.val)
    (j : Cycles n) (i : HistogramIndex n) (hi : i ∈ (full (marks n) (planSize n) j.val).cells) :
    Call.Valid (localOracle n v j) (root n j i) := by
  let t := stretchFactor (planSize n)
  have hp : 0 < t := by unfold t stretchFactor; omega
  have hn : (marks n).Nodup := List.nodup_dedup _
  refine ⟨(Nat.le_of_lt_succ j.isLt).trans (Nat.le_mul_of_pos_left _ hp),
    hn.map (fun _ _ h => Nat.mul_left_cancel hp h),?_,?_⟩
  · intro e he
    change e ∈ dilate t (marks n) at he
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
    obtain ⟨ha,hm,hf⟩ := (full (marks n) (planSize n) j.val).valid i hi x hx
    change 0 < t*x ∧ multAt t (multiplicities i) (t*x) ≤ j.val ∧
      sumAt t (sums i) (t*x) ≤ t*x*j.val
    simp only [multAt,sumAt,Nat.mul_div_cancel_left _ hp,mul_assoc]
    exact ⟨Nat.mul_pos hp ha,hm,Nat.mul_le_mul_left t hf⟩
  · intro b hb
    simp only [root] at hb
    unfold localOracle
    rw [dif_pos hb]
    exact hv _

theorem root_small (j : Cycles n) (i : HistogramIndex n) :
    Call.Small (inputBound k (totalSize n)) (root n j i) := by
  let M := poolSize k (totalSize n)
  have hm : planSize n ≤ M := (planSize_le n).trans (Nat.le_add_right _ _)
  have ht : stretchFactor (planSize n) ≤ stretchFactor M :=
    Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul hm hm)) _
  refine ⟨Nat.mul_le_mul ht hm,(Nat.le_of_lt_succ j.isLt).trans
    (hm.trans (Nat.le_mul_of_pos_left M (show 0 < stretchFactor M by unfold stretchFactor; omega))),?_⟩
  intro d hd
  change d ∈ dilate (stretchFactor (planSize n)) (marks n) at hd
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hd
  exact Nat.mul_le_mul ht ((planMarks_le n x hx).trans (Nat.le_add_left _ _))

theorem root_radius (j : Cycles n) (i : HistogramIndex n) :
    bound (root n j i).marks.length (inputBound k (totalSize n)) ≤ tupleBound k (totalSize n) := by
  apply le_envelope
  simp only [root,dilate,List.length_map]
  exact planMarks_length _ _

theorem scaled_bits (v : ↥(tupleQueries n) → ℕ) (hv : ∀ b, v b = a b.val)
    (j : Cycles n) (i : HistogramIndex n) (hi : i ∈ (full (marks n) (planSize n) j.val).cells)
    {d x c : ℕ} {L : List ℕ} {m f : ℕ → ℕ}
    (e : Call.Reach (root n j i) ⟨d::L,x,c,m,f⟩)
    (u : Fin ((Plan.make x c d).B+1)) :
    let p := Plan.make x c d
    (scale (p.C u) p.d p.S p.B p.H * Call.value (localOracle n v j) (Call.child d L x c m f u)).size
      ≤ Fits.bits (tupleBound k (totalSize n)) := by
  intro p
  exact (e.scaled (root_small n j i) (root_valid n v hv j i hi) u).trans
    (Row.poly_mono Fits.bits_poly (root_radius n j i))

end GraphCounts.Decode

namespace GraphCounts.UnaryVerifier
open Decode Mark Mark.Joint Decode.Row
variable {A Q : Type} [Fintype A] [Fintype Q] (V : UnaryVerifier A Q)

noncomputable def scaleBits (n : ℕ) := Fits.bits (V.queries n)
theorem scaleBits_poly : NatPolynomial V.scaleBits := Fits.bits_poly.comp V.queries_poly

theorem target_bound (n : ℕ) (b : V.Targets n) :
    tupleBound V.groups (totalSize (sizes b.val)) ≤ V.queries n :=
  (poly_mono (tupleBound_poly V.groups) (Layout.box_size b.val)).trans (Nat.le_succ _)

theorem scale_bits (n : ℕ) (b : V.Targets n) (v : ↥(tupleQueries (sizes b.val)) → ℕ)
    (hv : ∀ z, v z = a z.val) (j : Cycles (sizes b.val)) (i : HistogramIndex (sizes b.val))
    (hi : i ∈ (full (marks (sizes b.val)) (planSize (sizes b.val)) j.val).cells)
    {d x c : ℕ} {L : List ℕ} {m f : ℕ → ℕ}
    (e : Call.Reach (root (sizes b.val) j i) ⟨d::L,x,c,m,f⟩)
    (u : Fin ((Plan.make x c d).B+1)) :
    let p := Plan.make x c d
    (scale (p.C u) p.d p.S p.B p.H *
      Call.value (localOracle (sizes b.val) v j) (Call.child d L x c m f u)).size ≤
        V.scaleBits n :=
  (scaled_bits (sizes b.val) v hv j i hi e u).trans (poly_mono Fits.bits_poly (V.target_bound n b))

end GraphCounts.UnaryVerifier
