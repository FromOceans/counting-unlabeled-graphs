import GraphCounts.CheckWitness

/-! Read a certificate bit by popping the offset and word together.
The distinguished output stack records success by a single symbol. -/
namespace GraphCounts.While.Params
open Binary Multi Call Mark.Joint
namespace ScanBit

abbrev Port := Bool ⊕ Unit

def skip : Code Port Bool :=
  .loop (fun v => (v (.inl false)).isSome) (.act fun _ _ => .pop)

def mark : Act Port Bool := fun v j =>
  if j = .inr () ∧ v (.inl true) = some true then .push true else .idle

theorem skip_exec (k : ℕ) (w : Word) :
    Exec skip (Space.inputs Unit (unary k) w) (Space.inputs Unit [] (w.drop k)) (2*k+1) := by
  induction k generalizing w with
  | zero => exact Exec.stop rfl
  | succ k ih =>
    rw [show 2*(k+1)+1 = 1+1+(2*k+1) by omega]
    have e : update (fun _ : Port => Action.pop) (Space.inputs Unit (unary (k+1)) w) =
        Space.inputs Unit (unary k) w.tail := by
      funext i; rcases i with (i|i)
      · cases i <;> rfl
      · rfl
    refine Exec.more rfl (Exec.act _ _) ?_
    change Exec _ (update (fun _ : Port => Action.pop) _) _ _
    rw [e]
    -- The tail removes exactly one additional input position.
    simpa [List.drop_tail] using ih w.tail

end ScanBit
open ScanBit
variable {X : Type} {C : Params X} {f : X → Word} {i n : X → ℕ}

theorem Easy.bit (a : C.Easy f) (b : C.Small i) :
    C.Checks (fun z => (f z)[i z]? = some true) := by
  obtain ⟨r,hr,h⟩ := b.bound
  refine ⟨fun z => if (f z)[i z]? = some true then 1 else 0,?_,fun z => by dsimp only; split <;> simp_all⟩
  apply Easy.combine b a (.seq skip (.act mark)) (.inr ())
    (((NatPolynomial.const 2).mul hr).add (.const 3))
  intro z
  refine ⟨_,(Exec.seq (skip_exec (i z) (f z)) (Exec.act mark _)).within.weaken ?_,?_⟩
  · have := h z; omega
  · simp only [update,mark,Multi.column,Space.inputs,List.getElem?_drop,Nat.add_zero,true_and]
    split <;> rfl

theorem Checks.imp {p r : X → Prop} (a : C.Checks p) (b : C.Checks r) :
    C.Checks (fun x => p x → r x) :=
  (a.not.or b).congr (fun _ => imp_iff_not_or.symm)

theorem Checks.iff {p r : X → Prop} (a : C.Checks p) (b : C.Checks r) :
    C.Checks (fun x => p x ↔ r x) :=
  ((a.imp b).and (b.imp a)).congr (fun _ => iff_iff_implies_and_implies.symm)

theorem all_fin (a : C.Small n) (p : (x : X) → Fin (n x) → Prop)
    (b : (extend a).Checks (fun z => p z.1 z.2)) :
    C.Checks (fun x => ∀ i, p x i) := by
  apply (all_below a (fun x i => ∀ h : i < n x, p x ⟨i,h⟩)
    (b.congr (fun z => ⟨fun g _ => g,fun g => g z.2.isLt⟩))).congr
  exact fun _ => ⟨fun g i => g _ i.isLt i.isLt,fun g _ _ _ => g _⟩

theorem any_fin (a : C.Small n) (p : (x : X) → Fin (n x) → Prop)
    (b : (extend a).Checks (fun z => p z.1 z.2)) :
    C.Checks (fun x => ∃ i, p x i) :=
  (all_fin a (fun x i => ¬ p x i) b.not).not.congr (fun _ => by simp)

end GraphCounts.While.Params
