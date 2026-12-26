import GraphCounts.ThresholdDecision

/-! Two binary tracks on a single semi-infinite tape. A missing bit
is a blank. A single head starts and ends at the left endpoint. -/
namespace GraphCounts.WordTape
open While While.Params Multi Binary Tableau.Tape Mark.Joint

abbrev Cell := Option Bool × Option Bool

def Computes {X : Type} (size : X → ℕ) (x y f : X → Word) :=
  ∃ (T : ℕ → ℕ), NatPolynomial T ∧
    ∃ (A Q : Type) (_ : Fintype A) (_ : Fintype Q) (M : Transducer A Q)
      (enc : Cell → A), Function.Injective enc ∧ enc (none,none) = M.symbol false ∧
      ∀ z,
        let v := infiniteRun M.rule M.start (fun i => enc ((x z)[i]?,(y z)[i]?)) (T (size z))
        v.head = 0 ∧ M.halt v.state ∧ ∀ i, M.output (v.tape i) = (f z)[i]?

variable {I : Type}

def encode (src : I → Option Bool) (u : Cell) : Symbol (Call.Port I) Bool :=
  ⟨(false,none),u.1.isSome || u.2.isSome,false,fun i => match i with
    | .inl false => u.1
    | .inl true => u.2
    | .inr j => match src j with
      | none => none
      | some false => u.1
      | some true => u.2⟩

theorem encode_inj (src : I → Option Bool) : Function.Injective (encode src) := by
  intro u v h
  exact Prod.ext (congrArg (fun a => a.col (.inl false)) h)
    (congrArg (fun a => a.col (.inl true)) h)

theorem encode_blank (src : I → Option Bool) :
    encode src (none,none) = While.symbol (fun _ => none) false := by
  simp only [encode,While.symbol,Symbol.mk.injEq]
  refine ⟨trivial,rfl,trivial,?_⟩
  funext i
  rcases i with (b|j)
  · cases b <;> rfl
  · simp only
    rcases src j with _|(_|_) <;> rfl

theorem track_eq (src : I → Option Bool) (x y : Word) :
    (fun i => encode src (x[i]?,y[i]?)) =
    track (fun _ => (false,none)) (max x.length y.length) (Call.frame x y (Two.data src x y)) := by
  funext i
  simp only [encode,track,Symbol.mk.injEq,true_and]
  constructor
  · by_cases h : i < x.length <;> by_cases g : i < y.length <;> simp [h,g]
  · funext j
    rcases j with (b|j)
    · cases b <;> rfl
    · simp only [Multi.column,Call.frame,Two.data]
      rcases src j with _|(_|_) <;> rfl

theorem track_fits (src : I → Option Bool) (x y : Word) :
    Fits (Call.frame x y (Two.data src x y)) (max x.length y.length) := by
  intro j
  rcases j with (b|j)
  · cases b <;> simp [Call.frame]
  · simp only [Call.frame,Two.data]
    rcases src j with _|(_|_) <;> simp

variable {X : Type} {C : Params X} {x y f : X → Word}

theorem to_tape (a : C.Easy x) (b : C.Easy y) (v : C.Var → Bool)
    (args : ∀ z i, C.arg z i = if v i then y z else x z) (h : C.Easy f) :
    Computes C.size x y f := by
  classical
  obtain ⟨I,_,p,src,o,T,hT,e⟩ := h
  obtain ⟨r,hr,ar⟩ := a.length
  obtain ⟨l,hl,bl⟩ := b.length
  let s := fun i => (src i).map v
  let prog := (Space.right Bool I).lift p
  have t := hT.add (.const 1)
  refine ⟨_,t.mul ((((NatPolynomial.const 2).mul (hr.add hl)).add t).add (.const 2)),
    _,_,inferInstance,inferInstance,transducer prog (fun _ => none) (.inr o),encode s,
    encode_inj _,encode_blank s,fun z => ?_⟩
  obtain ⟨u,⟨k,g,hk⟩,w⟩ := e z
  have eq : C.initial src z = Two.data s (x z) (y z) := by
    funext i
    simp only [initial,Two.data,s]
    cases src i with
    | none => rfl
    | some i => simp only [Params.get,args,Option.map_some]; cases v i <;> rfl
  rw [eq] at g
  let m := max (x z).length (y z).length
  have le : m ≤ r (C.size z) + l (C.size z) := max_le
    ((ar z).trans (Nat.le_add_right _ _)) ((bl z).trans (Nat.le_add_left _ _))
  have d := run_store (machine prog (fun _ => false)) (fun _ => (false,none)) m
    ⟨boot prog,Call.frame (x z) (y z) (Two.data s (x z) (y z))⟩ (T (C.size z)+1)
    (track_fits s (x z) (y z))
  dsimp only at d
  rw [compile_le _ _ (Call.run g (x z) (y z)) hk] at d
  refine clock_answer _ _ (t := budget m (T (C.size z)+1)) (Nat.mul_le_mul_left _
    (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 le) le_rfl) le_rfl)) ?_
  rw [track_eq]
  simp only [transducer]
  refine ⟨d.1,?_,fun i => ?_⟩
  · rw [d.2.1]; rfl
  · rw [← w]; exact d.2.2 i (.inr o)

end GraphCounts.WordTape
