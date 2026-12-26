import GraphCounts.ExponentialEquivalence

/-! Count an initial segment of the fixed-width numerals. This turns
deterministic binary output into an exact number of witnesses. -/
namespace GraphCounts.Padding
open While While.Params Binary Mark.Joint

def rank {k : ℕ} (w : Fin k → Bool) : Fin (2^k) :=
  ⟨value (List.ofFn w), by simpa using value_lt (List.ofFn w)⟩

theorem rank_bijective (k : ℕ) : Function.Bijective (@rank k) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_,by simp⟩
  intro w v e
  have h : value (List.ofFn w) = value (List.ofFn v) := congrArg Fin.val e
  have eq : code (List.ofFn w) = code (List.ofFn v) := by
    simp only [code_eq,h,scale,List.length_ofFn]
  apply List.ofFn_injective
  simpa only [unpack_code] using congrArg unpack eq

def initialEquiv {k m : ℕ} (b : m ≤ k) : {i : Fin k // i.val < m} ≃ Fin m where
  toFun i := ⟨i.val.val,i.property⟩
  invFun i := ⟨Fin.castLE b i,i.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem rank_count {m k : ℕ} (b : m ≤ 2^k) :
    Nat.card {w : Fin k → Bool // value (List.ofFn w) < m} = m := by
  let e := Equiv.ofBijective _ (rank_bijective k)
  have r : {w : Fin k → Bool // value (List.ofFn w) < m} ≃ {i : Fin (2^k) // i.val < m} :=
    e.subtypeEquiv (fun _ => Iff.rfl)
  exact (Nat.card_congr (r.trans (initialEquiv b))).trans (Nat.card_fin m)

variable {X : Type} {C : Params X} {w : X → Word} {f : X → ℕ}

theorem numeral (h : C.Easy w) : C.Large (fun z => value (w z)) := by
  have a : C.Large (fun z => code (w z)) := by
    unfold Large
    simp only [code_bits]
    exact h.append (Params.const C [true])
  have s : C.Large (fun z => scale (w z)) := Large.shift h.width
  simpa only [code_eq,Nat.add_sub_cancel] using a.sub s

theorem test_rank (h : C.Large f) (v : C.Easy w) :
    C.Checks (fun z => value (w z) < f z) :=
  (h.le (numeral v)).not.congr (fun _ => not_le)

theorem output_room (h : C.Large f) : ∃ q : ℕ → ℕ, NatPolynomial q ∧
    ∀ z, f z ≤ 2^q (C.size z) := by
  obtain ⟨q,t,b⟩ := Easy.length h
  refine ⟨q,t,fun z => Nat.le_of_lt (Nat.size_le.mp ?_)⟩
  rw [← Nat.size_eq_bits_len]
  exact b z

theorem fe_sharpE {g : Word → ℕ} (h : FE g) : SharpE g := by
  obtain ⟨q,b,t⟩ := output_room h
  have v : (binaryCert b).Large (fun z => g z.1) := Preserves.large (first_input b) h
  have w : (binaryCert b).Easy (fun z => List.ofFn z.2) := argument (binaryCert b) true
  exact ⟨_,b,_,test_rank v w,fun x => (rank_count (t x)).symm⟩

theorem graph_iff_FE_eq_SharpE : GraphTapePoly ↔ FE = SharpE := by
  rw [graph_iff_sharpE]
  exact ⟨fun h => funext fun f => propext ⟨fe_sharpE,h f⟩,fun e f h => by rw [e]; exact h⟩

def UnaryFP (g : ℕ → ℕ) := TapePoly (fun n => (g n).bits)

theorem fp_counting {g : ℕ → ℕ} (h : UnaryFP g) : UnaryCounting g := by
  have a : root.Small id := root_poly .var
  have u : root.Large g := a.apply_word (TapePoly.stack h)
  obtain ⟨q,b,t⟩ := output_room u
  let C := certificates b
  have n : C.Small (fun z => z.1) := argument C false
  have v : C.Large (fun z => g z.1) := n.apply_word (TapePoly.stack h)
  have w : C.Easy (fun z => List.ofFn z.2) := argument C true
  convert cert_count b (test_rank v w) using 1
  funext i
  exact (rank_count (t i)).symm

theorem graph_iff_FP_eq_counting : GraphTapePoly ↔ UnaryFP = UnaryCounting := by
  rw [graph_iff_unary_counting]
  constructor
  · exact fun h => funext fun f => propext ⟨fp_counting,h f⟩
  · intro e f h
    change UnaryFP f
    rw [e]
    exact h

theorem counting_collapse_iff : UnaryFP = UnaryCounting ↔ FE = SharpE :=
  graph_iff_FP_eq_counting.symm.trans graph_iff_FE_eq_SharpE

end GraphCounts.Padding
