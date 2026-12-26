import GraphCounts.PrefixContext

/-! A fixed single tape with two input tracks. The initial symbol at
a cell is a fixed injective encoding of the unary bit and answer bit
at that same cell. There is no input-dependent setup. -/
namespace GraphCounts
open Tableau.Tape GridClause.Layout.Joint.Source.Certificate Mark.Joint Binary

def AnswerTape (answers output : ℕ → Word) :=
  ∃ (T : ℕ → ℕ), NatPolynomial T ∧
    ∃ (A Q : Type) (_ : Fintype A) (_ : Fintype Q)
      (M : Transducer A Q) (encode : Track → A), Function.Injective encode ∧
      ∀ n,
        let z := infiniteRun M.rule M.start
          (fun i => encode (decide (i < n), (answers n)[i]?)) (T n)
        z.head = 0 ∧ M.halt z.state ∧ ∀ i, M.output (z.tape i) = (output n)[i]?

theorem clock_answer {A Q : Type} (M : Transducer A Q) (x : ℕ → A)
    {t T : ℕ} (b : t ≤ T) {w : Word}
    (h : let z := infiniteRun M.rule M.start x t
         z.head = 0 ∧ M.halt z.state ∧ ∀ i, M.output (z.tape i) = w[i]?) :
    let z := infiniteRun M.rule M.start x T
    z.head = 0 ∧ M.halt z.state ∧ ∀ i, M.output (z.tape i) = w[i]? := by
  induction T, b using Nat.le_induction with
  | base => exact h
  | succ k _ ih =>
    have e : infiniteRun M.rule M.start x (k+1) = infiniteRun M.rule M.start x k :=
      While.Head.frozen M _ ih.2.1
    rw [e]
    exact ih

namespace While.Params
open Multi Call
variable {I : Type} (u : Supply)

def pairSymbol (src : I → Option Bool) (x : Track) : Symbol I Bool :=
  ⟨x,x.1 || x.2.isSome,false,fun j => match src j with
    | none => none
    | some false => if x.1 then some true else none
    | some true => x.2⟩

theorem symbol_inj (src : I → Option Bool) : Function.Injective (pairSymbol src) :=
  fun _ _ eq => congrArg Symbol.raw eq

def answerSpan (n : ℕ) (w : Word) := max n w.length

theorem pair_input (src : I → Option u.ctx.Var) (n : ℕ) :
    (fun i => pairSymbol src (decide (i < n), (u.word n)[i]?)) =
      track (fun i => (decide (i < n),(u.word n)[i]?))
        (answerSpan n (u.word n)) (u.ctx.initial src n) := by
  funext i
  simp only [pairSymbol,track,Symbol.mk.injEq,true_and]
  constructor
  · by_cases hi : i < (u.word n).length <;> simp [answerSpan,hi]
  · funext j
    change I → Option Bool at src
    simp only [Multi.column,initial]
    cases e : src j with
    | none => rfl
    | some b =>
      cases b
      · simp [get,Supply.ctx,unary,List.getElem?_replicate]
      · rfl

theorem pair_fits (src : I → Option u.ctx.Var) (n : ℕ) :
    Fits (u.ctx.initial src n) (answerSpan n (u.word n)) := by
  intro j
  change I → Option Bool at src
  unfold initial
  cases e : src j with
  | none => exact Nat.zero_le _
  | some b => cases b <;> simp [get,Supply.ctx,unary,answerSpan]

theorem Supply.tape {f : ℕ → Word} (v : u.ctx.Easy f) :
    AnswerTape (fun n => u.word n) f := by
  classical
  obtain ⟨I,_,p,src,o,T,hT,e⟩ := v
  have b := u.ctx.poly
  have a := hT.add (.const 1)
  refine ⟨_,a.mul ((((NatPolynomial.const 2).mul b).add a).add (.const 2)),
    _,_,inferInstance,inferInstance,transducer p (fun _ => none) o,pairSymbol src,
    symbol_inj _,fun n => ?_⟩
  let m := answerSpan n (u.word n)
  have le : m ≤ u.ctx.cap n := max_le (Nat.le_add_right _ _)
    ((u.fits n).trans (Nat.le_add_left _ _))
  obtain ⟨s,⟨k,x,hk⟩,v⟩ := e n
  have z := run_store (machine p (fun _ => false))
    (fun i => (decide (i < n),(u.word n)[i]?)) m
    ⟨boot p,u.ctx.initial src n⟩ (T n+1) (pair_fits u src n)
  dsimp only at z
  rw [compile_le _ _ x (show k ≤ T n from hk)] at z
  refine clock_answer _ _ (t := budget m (T n+1)) (Nat.mul_le_mul_left _ (Nat.add_le_add
    (Nat.add_le_add (Nat.mul_le_mul_left 2 le) le_rfl) le_rfl)) ?_
  rw [pair_input u src n]
  simp only [transducer]
  refine ⟨z.1,?_,fun i => ?_⟩
  · rw [z.2.1]; rfl
  · rw [← v]; exact z.2.2 i o

theorem on_answer_tape {q : ℕ → ℕ} (h : NatPolynomial q) {f : ℕ → Word}
    (v : (supplied h).Easy f) : AnswerTape (fun n => graphBits (q n)) f :=
  (graphSupply h).tape v

end While.Params
end GraphCounts
