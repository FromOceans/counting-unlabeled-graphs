import GraphCounts.WordTapeEquiv

/-! Exact exponential clocks for single-tape computations. The clock
depends on the first word only. Both tracks are initialized at cell zero. -/
namespace GraphCounts.WordTape
open While While.Params Tableau.Tape Binary Mark.Joint Padding

def clock (c : ℕ) (x : Word) := 2^((x.length+1)*c)

def ticks (c s : ℕ) := (s*2)^c

theorem ticks_poly (c : ℕ) : NatPolynomial (ticks c) :=
  (NatPolynomial.var.mul (.const 2)).pow c

theorem ticks_eq (c : ℕ) (x : Word) : ticks c (scale x) = clock c x := by
  rw [ticks,scale,clock,pow_mul,pow_succ]

theorem exp_bound {T : ℕ → ℕ} (h : NatPolynomial T) :
    ∃ c, ∀ x, T (scale x) ≤ clock c x := by
  obtain ⟨r,d,b⟩ := polynomial_envelope h
  refine ⟨r+d,fun x => ?_⟩
  have w : 1 ≤ scale x := Nat.two_pow_pos _
  rw [← ticks_eq,ticks,pow_add]
  exact (b _).trans (Nat.mul_le_mul (Nat.lt_pow_self (by omega)).le
    (Nat.pow_le_pow_left (by omega) _))

variable {X : Type} {x y f : X → Word} {P : X → Prop}

def RunsE (x y f : X → Word) :=
  ∃ (c : ℕ) (A Q : Type) (_ : Fintype A) (_ : Fintype Q) (M : Transducer A Q)
      (enc : Cell → A), Function.Injective enc ∧ enc (none,none) = M.symbol false ∧
      ∀ z,
        let v := infiniteRun M.rule M.start (fun i => enc ((x z)[i]?,(y z)[i]?)) (clock c (x z))
        v.head = 0 ∧ M.halt v.state ∧ ∀ i, M.output (v.tape i) = (f z)[i]?

theorem runs_iff : RunsE x y f ↔ Computes (fun z => scale (x z)) x y f := by
  constructor
  · rintro ⟨c,A,Q,a,b,M,enc,i,d,e⟩
    refine ⟨_,ticks_poly c,A,Q,a,b,M,enc,i,d,fun z => ?_⟩
    rw [ticks_eq]
    exact e z
  · rintro ⟨T,t,A,Q,a,b,M,enc,i,d,e⟩
    obtain ⟨c,h⟩ := exp_bound t
    exact ⟨c,A,Q,a,b,M,enc,i,d,fun z => clock_answer _ _ (h (x z)) (e z)⟩

def TestE (x y : X → Word) (P : X → Prop) :=
  ∃ b : X → Bool, (∀ z, b z = true ↔ P z) ∧ RunsE x y (fun z => [b z])

theorem test_iff : TestE x y P ↔ Decides (fun z => scale (x z)) x y P := by
  simp only [TestE,Decides,runs_iff]

def FunctionE (g : Word → ℕ) := RunsE id (fun _ => []) (fun x => (g x).bits)

def DecisionE (L : Word → Prop) := TestE id (fun _ => []) L

def CheckE {q : ℕ → ℕ} (P : Sample q → Prop) :=
  TestE Sigma.fst (fun z => List.ofFn z.2) P

theorem function_iff (g : Word → ℕ) : FunctionE g ↔ FE g :=
  runs_iff.trans (word_compute _)

theorem decision_iff (L : Word → Prop) : DecisionE L ↔ DetE L :=
  test_iff.trans (word_decide _)

theorem check_iff {q : ℕ → ℕ} (h : NatPolynomial q) (P : Sample q → Prop) :
    CheckE P ↔ (binaryCert h).Checks P :=
  test_iff.trans (verify_iff h P)

end GraphCounts.WordTape
