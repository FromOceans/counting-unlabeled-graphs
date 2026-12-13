import GraphCounts.SweepTime

/-! Encode the prescribed unary and certificate tracks without an
initialization pass. The retained raw symbol makes the codec injective. -/
namespace GraphCounts.Multi
open Tableau.Tape GridClause.Layout.Joint.Source.Certificate
variable {I A Q : Type} {q : ℕ}

inductive Source (A : Type) where
  | empty
  | unary (a : A)
  | certificate (f : Bool → A)
  | paired (f : Track → A)

def active (x : Track) := x.1 || x.2.isSome

def readSource (x : Track) : Source A → Option A
  | .empty => none
  | .unary a => if x.1 then some a else none
  | .certificate f => x.2.map f
  | .paired f => if active x then some (f x) else none

def loadSource (n : ℕ) (w : Fin q → Bool) : Source A → List A
  | .empty => []
  | .unary a => List.replicate n a
  | .certificate f => List.ofFn fun i => f (w i)
  | .paired f => List.ofFn fun i : Fin (max n q) => f (put n w i)

theorem active_put (n : ℕ) (w : Fin q → Bool) (i : ℕ) :
    active (put n w i) = decide (i < max n q) := by
  by_cases a : i < n <;> by_cases b : i < q <;> simp [active,put,a,b]

theorem load_eq (n : ℕ) (w : Fin q → Bool) (i : ℕ) (a : Source A) :
    (loadSource n w a)[i]? = readSource (put n w i) a := by
  cases a with
  | empty => simp [loadSource,readSource]
  | unary a =>
    by_cases h : i < n <;> simp [loadSource,readSource,put,h]
  | certificate f =>
    by_cases h : i < q <;> simp [loadSource,readSource,put,h]
  | paired f =>
    simp only [loadSource,readSource,active_put,List.getElem?_ofFn,decide_eq_true_eq]
    split <;> rfl

variable (src : I → Source A) (n : ℕ) (w : Fin q → Bool)

def start (q₀ : Q) : State I A Q := ⟨q₀,fun i => loadSource n w (src i)⟩

theorem start_fits (q₀ : Q) : Fits (start src n w q₀).data (max n q) := by
  intro i
  simp only [start]
  cases src i <;> simp [loadSource]

def codec : Codec (Symbol I A) where
  toFun x := ⟨x,active x,false,fun i => readSource x (src i)⟩
  inj' := by intro x y h; exact congrArg Symbol.raw h

theorem input_eq (q₀ : Q) :
    (⟨Unary.initial (codec src) n q w,0,.ready q₀⟩ : TapeState I A Q) =
      home (put n w) (max n q) (start src n w q₀) := by
  unfold home
  congr 1
  funext i
  simp [Unary.initial,codec,track,start,active_put]
  funext j
  exact (load_eq n w i (src j)).symm

theorem run_input (M : Machine I A Q) (q₀ : Q) (t : ℕ) :
    (infiniteRun (rule M) (.ready q₀) (Unary.initial (codec src) n q w)
      (budget (max n q) t)).state = .ready (((advance M)^[t] (start src n w q₀)).control) := by
  rw [infiniteRun,run_eq,input_eq]
  exact simulate _ _ _ _ _ (start_fits _ _ _ _)

end GraphCounts.Multi
