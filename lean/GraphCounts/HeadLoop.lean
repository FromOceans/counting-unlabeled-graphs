import GraphCounts.HeadMotion

/-! Run until the first halting state. The frozen-state property ensures
that stopping early agrees with the configuration at the time bound. -/
namespace GraphCounts.While.Head
open Multi Binary Tableau.Tape
variable {A Q : Type} (M : Transducer A Q)
noncomputable section
open scoped Classical

def blank := M.symbol false

def active : Test (Port A Q) Bool := fun w =>
  decide (¬ M.halt (control (M.start,blank M) w).1)

def simulate : Code (Port A Q) Bool := .loop (active M) (.act (tick (blank M) M.start M.rule))

theorem active_eq (z : Local A Q) :
    active M (column (bank z []) 0) = true ↔ ¬ M.halt z.q := by
  simp only [active,control_eq,decide_eq_true_eq]

theorem frozen (z : Config ℕ A Q) (h : M.halt z.state) :
    Tableau.Tape.step shift M.rule z = z := by
  obtain ⟨a,b,c⟩ := M.frozen z.state h (z.tape z.head)
  simp only [Tableau.Tape.step,a,b,c,shift]
  congr 1
  funext i
  split <;> simp_all

theorem simulate_exec (z : Local A Q) (t : ℕ)
    (h : M.halt (((Tableau.Tape.step shift M.rule)^[t] (decode (blank M) z)).state)) :
    ∃ v, Within (simulate M) (bank z []) (bank v []) (2*t+1) ∧
      decode (blank M) v = (Tableau.Tape.step shift M.rule)^[t] (decode (blank M) z) := by
  induction t generalizing z with
  | zero =>
    have e : active M (column (bank z []) 0) = false :=
      Bool.eq_false_iff.mpr (fun a => (active_eq M z).mp a h)
    exact ⟨z,(Exec.stop e).within,rfl⟩
  | succ t ih =>
    by_cases d : M.halt z.q
    · have e : active M (column (bank z []) 0) = false :=
        Bool.eq_false_iff.mpr (fun a => (active_eq M z).mp a d)
      exact ⟨z,(Exec.stop e).within.weaken (by omega),
        (Function.iterate_fixed (frozen M (decode (blank M) z) d) _).symm⟩
    · rw [Function.iterate_succ_apply,← decode_step] at h ⊢
      obtain ⟨v,g,u⟩ := ih _ h
      rw [show 2*(t+1)+1 = 1+1+(2*t+1) by omega]
      exact ⟨v,Within.more ((active_eq M z).mpr d) (tick_exec _ _ _ _ _).within g,u⟩

def source : Port A Q → Option Bool
  | .r a => some (decide (M.symbol true = a))
  | _ => none

def initial (n : ℕ) : Local A Q :=
  ⟨[],M.symbol (decide (0 < n)),List.replicate (n-1) (M.symbol true),M.start⟩

def init : Act (Port A Q) Bool := fun w i => match i with
  | .r _ => .pop
  | .reg q a =>
    let c := M.symbol (w (.r (blank M))).isSome
    if mark (M.start,c) (q,a) then .push true else .idle
  | _ => .idle

theorem init_exec (n : ℕ) :
    Exec (.act (init M)) (unaryData (source M) n) (bank (initial M n) []) 1 := by
  convert Exec.act (init M) (unaryData (source M) n) using 1
  funext i
  cases i with
  | l | out => rfl
  | r a =>
    cases n <;> simp [initial,bank,line,update,init,applyAction,unaryData,source]
  | reg q a =>
    cases n <;> simp [initial,bank,Arith.latch,update,init,column,unaryData,source,
      List.replicate_succ] <;> split <;> rfl

theorem initial_eq (n : ℕ) :
    decode (blank M) (initial M n) =
      ⟨fun i => M.symbol (decide (i < n)),0,M.start⟩ := by
  simp only [decode,initial,List.reverse_nil,List.nil_append,List.length_nil]
  congr 1
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    by_cases e : i < n-1
    · simp [read,e,show i+1 < n by omega]
    · simp [read,e,show ¬ i+1 < n by omega,blank]

end
end GraphCounts.While.Head
