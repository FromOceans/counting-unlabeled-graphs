import GraphCounts.VerifierRun

/-! Closure of the unary counting class under arbitrary polynomial-time
changes of index with unary output. Compute the index inside the
verifier, truncate the certificate and reject a nonzero suffix. -/
namespace GraphCounts.Padding
open While While.Params Binary Mark.Joint

variable {q r : ℕ → ℕ} {i : ℕ → ℕ}

def pretest (room : ∀ n, q (i n) ≤ r n) (P : Instance q → Prop) (z : Instance r) :=
  fits (room z.1) (fun w => P ⟨i z.1,w⟩) z.2

theorem reindex_check (b : NatPolynomial q) (c : NatPolynomial r)
    (s : root.Small i) (room : ∀ n, q (i n) ≤ r n) {P : Instance q → Prop}
    (v : (certificates b).Checks P) :
    (certificates c).Checks (pretest room P) := by
  let u : Instance r → Instance q := fun z => ⟨i z.1,restrictBits (room z.1) z.2⟩
  let C := certificates c
  have n : C.Small (fun z => z.1) := argument C false
  have w : C.Easy (fun z => List.ofFn z.2) := argument C true
  have a : C.Small (fun z => i z.1) := n.apply_word (to_stack s)
  have l := a.poly b
  have t := n.poly c
  have e : C.Easy (fun z => List.ofFn (u z).2) := by
    have z := w.first l (fun z => by rw [List.length_ofFn]; exact room _)
    simpa only [take_bits (room _)] using z
  have h : Preserves (certificates b) C u := by
    intro f hf
    exact two_inputs (D := certificates b) (u := u) a e id
      (by intro z j; cases j <;> rfl) a.bound hf
  obtain ⟨f,d,g⟩ := v
  have p : C.Checks (fun z => P (u z)) := ⟨_,h.small d,fun z => g _⟩
  refine Checks.and p ?_
  apply all_fin t
  have j := index_small t
  refine ((l.weaken t).le j).imp ?_
  apply ((w.weaken t).bit j).not.congr
  intro z
  simp

theorem unary_reindex {f : ℕ → ℕ} (h : UnaryCounting f) (s : root.Small i) :
    UnaryCounting (fun n => f (i n)) := by
  obtain ⟨A,Q,a,b,V,rfl⟩ := h
  letI := a
  letI := b
  obtain ⟨r,c,t⟩ := (s.poly V.length_poly).bound
  have room : ∀ n, V.length (i n) ≤ r n := t
  have v := reindex_check V.length_poly c s room (VerifierSim.check_verifier V)
  convert cert_count c v using 1
  funext n
  exact Nat.card_congr (restrictEquiv (room n) (VerifierSim.accepts V (i n))).symm

theorem unary_to_binary {f : ℕ → ℕ} (h : UnaryCounting f) :
    SharpE (fun x => f (value x)) := by
  obtain ⟨A,Q,a,b,V,rfl⟩ := h
  letI := a
  letI := b
  exact lift_count V.length_poly (VerifierSim.check_verifier V)

theorem binary_to_unary {f : Word → ℕ} (h : SharpE f) :
    UnaryCounting (fun n => f n.bits) := by
  have u : root.Small (fun n => code n.bits) := bits_input.small code_small
  simpa only [unpack_code] using unary_reindex (unary_pad h) u

theorem binary_counting_iff (f : ℕ → ℕ) :
    SharpE (fun x => f (value x)) ↔ UnaryCounting f := by
  refine ⟨fun h => ?_,unary_to_binary⟩
  simpa only [of_nat] using binary_to_unary h

theorem binary_nondet_iff (L : ℕ → Prop) :
    NondetE (fun x => L (value x)) ↔ UnaryLanguage L := by
  rw [language_iff]
  constructor
  · intro h
    obtain ⟨f,b,e⟩ := nondet_count h
    refine ⟨_,binary_to_unary b,fun n => ?_⟩
    simpa only [of_nat] using e n.bits
  · rintro ⟨f,g,e⟩
    obtain ⟨q,b,P,v,t⟩ := unary_to_binary g
    refine ⟨q,b,P,v,fun x => ?_⟩
    have eq : f (value x) = number P x := t x
    exact (e _).trans ((iff_of_eq (congrArg (0 < ·) eq)).trans (WordTape.number_pos P x))

theorem binary_det_iff (L : ℕ → Prop) :
    DetE (fun x => L (value x)) ↔ UnaryP L := by
  rw [unary_decision]
  constructor
  · rintro ⟨f,b,e⟩
    refine ⟨_,bits_input.small b,fun n => ?_⟩
    simpa only [of_nat] using e n.bits
  · rintro ⟨f,b,e⟩
    have t : input.Small (fun x => f (value x)) := value_small.apply_word (to_stack b)
    exact ⟨_,t,fun x => e _⟩

theorem binary_bit_iff (L : ℕ → Prop) :
    BitE (fun x => L (value x)) ↔ BitLayer.UnaryMP L := by
  constructor
  · rintro ⟨f,j,h,b,e⟩
    refine ⟨_,_,binary_to_unary h,(to_stack (bits_input.small b)).tape,fun n => ?_⟩
    simpa only [of_nat] using e n.bits
  · rintro ⟨f,j,h,b,e⟩
    have t : input.Small (fun x => j (value x)) := value_small.apply_word b.stack
    exact ⟨_,_,unary_to_binary h,t,fun x => e _⟩

end GraphCounts.Padding
