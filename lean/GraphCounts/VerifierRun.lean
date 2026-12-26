import GraphCounts.FrozenVerifier

/-! Read the accepting state directly after the last simulated step.
The original verifier need not return its head to the origin. -/
namespace GraphCounts.VerifierSim
open While While.Head Multi Binary Tableau.Tape WordTape
variable {A Q : Type} (V : UnaryVerifier A Q)
noncomputable section
open scoped Classical

def verdict : Act (Head.Port A Q) Bool := fun w i => match i with
  | .out => .push (decide (V.accept (control (V.start,blank (asMachine V)) w).1))
  | _ => .idle

theorem verdict_exec (z : Local A Q) :
    Exec (.act (verdict V)) (bank z []) (bank z [decide (V.accept z.q)]) 1 := by
  convert Exec.act (verdict V) (bank z []) using 1
  funext i
  cases i with
  | out => simp only [update,verdict,control_eq]; rfl
  | _ => rfl

def evaluate : Code (Head.Port A Q) Bool :=
  let M := asMachine V
  .seq (rewind (blank M)) (.seq (.act (seed M)) (.seq (simulate M) (.act (verdict V))))

theorem evaluate_exec (s : List A) (t : ℕ) (P : Prop)
    (h : let v := infiniteRun (frozenRule V) V.start (Head.read (blank (asMachine V)) s) t
         V.halt v.state ∧ (V.accept v.state ↔ P)) :
    ∃ z, Within (evaluate V) (rows Q s.reverse []) z (2*s.length+2*t+7) ∧
      z .out = [decide P] := by
  let M := asMachine V
  change M.halt (infiniteRun M.rule M.start (Head.read (blank M) s) t).state ∧
    (V.accept (infiniteRun M.rule M.start (Head.read (blank M) s) t).state ↔ P) at h
  rw [infiniteRun,run_eq,← start_eq M s] at h
  obtain ⟨z,⟨k,u,hk⟩,e⟩ := simulate_exec M (startAt M s) t h.1
  rw [← e] at h
  have c := rewind_exec Q (blank M) s.reverse []
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at c
  refine ⟨_,⟨_,Exec.seq c (Exec.seq (seed_exec M s)
    (Exec.seq u (verdict_exec V z))),by omega⟩,?_⟩
  change [decide (V.accept z.q)] = [decide P]
  have eq : V.accept z.q ↔ P := h.2
  simp only [eq]

def program : Call.Prog (Head.Port A Q) :=
  .seq (load (encode V)) ((Space.right Bool _).lift (evaluate V))

theorem program_exec (n : ℕ) (w : Fin (V.length n) → Bool) :
    ∃ z, Within (program V) (Space.inputs (Head.Port A Q) (Call.unary n) (List.ofFn w)) z
      (4*(n+V.length n)+2*V.time n+9) ∧ z (.inr .out) = [decide (accepts V n w)] := by
  obtain ⟨s,l,r,⟨m,a,g⟩⟩ := load_exec Q (encode V) (n+V.length n) (Call.unary n)
    (List.ofFn w) (by simp [Call.unary]) (by simp) []
  have eq : Space.inputs (Head.Port A Q) (Call.unary n) (List.ofFn w) =
      Call.frame (Call.unary n) (List.ofFn w) (rows Q [] []) := by
    funext i
    rcases i with (b|j)
    · cases b <;> rfl
    · cases j <;> rfl
  rw [List.append_nil,← eq] at a
  have re : Head.read (blank (asMachine V)) s = Unary.initial V.codec n _ w :=
    (funext r).trans (input_eq V n w)
  have h := finished V n w
  dsimp only at h
  rw [← re] at h
  obtain ⟨z,⟨k,d,u⟩,v⟩ := evaluate_exec V s (V.time n) (accepts V n w) h
  exact ⟨_,⟨_,Exec.seq a (Call.run d [] []),by omega⟩,v⟩

theorem check_verifier [Fintype A] [Fintype Q] :
    (Params.certificates V.length_poly).Checks (fun z => accepts V z.1 z.2) := by
  classical
  let C := Params.certificates V.length_poly
  have a : C.Easy (fun z => Call.unary z.1) := Params.argument C false
  have b : C.Easy (fun z => List.ofFn z.2) := Params.argument C true
  have r : C.Easy (fun z => [decide (accepts V z.1 z.2)]) := by
    apply a.combine b (program V) (.inr .out)
      ((((Mark.Joint.NatPolynomial.const 4).mul (.add .var V.length_poly)).add
        ((Mark.Joint.NatPolynomial.const 2).mul V.time_poly)).add (.const 9))
    exact fun z => program_exec V z.1 z.2
  exact (r.bit (Params.Small.const C 0)).congr (fun z => by simp)

end
end GraphCounts.VerifierSim
