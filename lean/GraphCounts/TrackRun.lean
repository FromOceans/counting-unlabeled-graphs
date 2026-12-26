import GraphCounts.TrackLoad

/-! Start the usual two-stack head simulation from a decoded list,
then extract the complete output track. -/
namespace GraphCounts.WordTape
open While While.Head Multi Binary Tableau.Tape
variable {A Q : Type} (M : Transducer A Q)
noncomputable section
open scoped Classical

def startAt (s : List A) : Local A Q := ⟨[],s.headD (blank M),s.tail,M.start⟩

theorem start_eq (s : List A) :
    decode (blank M) (startAt M s) = ⟨Head.read (blank M) s,0,M.start⟩ := by
  cases s with
  | cons => rfl
  | nil =>
    have e := read_append_blank (blank M) []
    exact congrArg (fun tape => Config.mk tape 0 M.start) e

def seed : Act (Head.Port A Q) Bool := fun v i => match i with
  | .r _ => .pop
  | .reg q a =>
    let c := top (blank M) (fun x => v (.r x))
    if mark (M.start,c) (q,a) then .push true else .idle
  | _ => .idle

theorem seed_exec (s : List A) :
    Exec (.act (seed M)) (rows Q [] s) (bank (startAt M s) []) 1 := by
  convert Exec.act (seed M) (rows Q [] s) using 1
  funext i
  cases i with
  | out | l => rfl
  | r a => cases s <;> rfl
  | reg q a =>
    have e : top (blank M) (fun x => column (rows Q [] s) 0 (.r x)) =
        s.headD (blank M) := top_eq _ _
    simp only [update,seed,e,rows,bank,startAt,Arith.latch]
    split <;> rfl

def drive : Code (Head.Port A Q) Bool :=
  .seq (rewind (blank M)) (.seq (.act (seed M)) (.seq (simulate M) (extract M)))

theorem drive_exec (s : List A) (t : ℕ) (f : Word)
    (h : let v := infiniteRun M.rule M.start (Head.read (blank M) s) t
         v.head = 0 ∧ M.halt v.state ∧ ∀ i, M.output (v.tape i) = f[i]?) :
    ∃ z, Within (drive M) (rows Q s.reverse []) z (4*s.length+6*t+13) ∧
      z .out = f.reverse := by
  dsimp only at h
  rw [infiniteRun,run_eq,← start_eq M s] at h
  obtain ⟨z,⟨k,u,hk⟩,e⟩ := simulate_exec M (startAt M s) t h.2.1
  rw [← e] at h
  have a := seed_exec M s
  have b := extract_exec M z f h.1 h.2.2
  have c := rewind_exec Q (blank M) s.reverse []
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at c
  have fit : Fits (rows Q [] s) s.length := by
    intro i
    cases i <;> simp [rows,line]
  have d := u.fits (a.fits fit) (.r (blank M))
  simp only [bank,line,List.length_map] at d
  exact ⟨_,⟨_,Exec.seq c (Exec.seq a (Exec.seq u b)),by omega⟩,rfl⟩

def runner (enc : Cell → A) : Call.Prog (Head.Port A Q) :=
  .seq (load enc) ((Space.right Bool _).lift (drive M))

theorem run_exec (enc : Cell → A) (be : enc (none,none) = M.symbol false)
    (x y f : Word) (t : ℕ)
    (h : let v := infiniteRun M.rule M.start (fun i => enc (x[i]?,y[i]?)) t
         v.head = 0 ∧ M.halt v.state ∧ ∀ i, M.output (v.tape i) = f[i]?) :
    ∃ z, Within (runner M enc) (Space.inputs (Head.Port A Q) x y) z
      (6*(x.length+y.length)+6*t+15) ∧ z (.inr .out) = f.reverse := by
  obtain ⟨s,l,r,⟨m,a,g⟩⟩ := load_exec Q enc (x.length+y.length) x y
    (Nat.le_add_right _ _) (Nat.le_add_left _ _) []
  have eq : Space.inputs (Head.Port A Q) x y = Call.frame x y (rows Q [] []) := by
    funext i
    rcases i with (b|j)
    · cases b <;> rfl
    · cases j <;> rfl
  rw [List.append_nil,← eq] at a
  have re : Head.read (blank M) s = fun i => enc (x[i]?,y[i]?) := by
    rw [blank,← be]
    exact funext r
  rw [← re] at h
  obtain ⟨z,⟨k,d,u⟩,w⟩ := drive_exec M s t f h
  exact ⟨_,⟨_,Exec.seq a (Call.run d [] []),by omega⟩,w⟩

end
end GraphCounts.WordTape
