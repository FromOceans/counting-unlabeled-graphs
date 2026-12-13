import GraphCounts.OperandTrace

/-! Reconstruct the stack program with traced operands. The charge includes
the forward and reverse instruction counters, once per instruction. -/
namespace GraphCounts.Flat
open Register Arithmetic Stack

def counters (d : ℕ) := cost [⟨.sub,d,1⟩,⟨.add,d-1,1⟩]

def rebuild : List Line → ℕ → Program → Program × ℕ
  | [],_,p => (p,0)
  | a::l,d,p =>
    let x := operand (d-1) a.x
    let y := operand (d-1) a.y
    let t := rebuild l (d-1) (.push a.op x.1 y.1 p)
    (t.1,t.2+counters d+cost x.2+cost y.2)

def lineFees : List Line → ℕ → ℕ
  | [],_ => 0
  | a::l,d => lineFees l (d-1)+counters d+cost (operand (d-1) a.x).2+
      cost (operand (d-1) a.y).2

theorem rebuild_eq (l : List Line) (d : ℕ) (p : Program) :
    rebuild l d p = (rewind l d p,lineFees l d) := by
  induction l generalizing d p with
  | nil => rfl
  | cons a l ih => simp only [rebuild,ih,operand_eq,rewind,lineFees]

def rebuildAll (s : State) (x : Ref) :=
  let a := operand s.count x
  let t := rebuild s.lines s.count (.stop a.1)
  (t.1,t.2+cost a.2)

theorem rebuildAll_eq (s : State) (x : Ref) :
    rebuildAll s x = (finish s x,lineFees s.lines s.count + cost (operand s.count x).2) := by
  simp only [rebuildAll,finish,rebuild_eq,operand_eq]

theorem counters_le {d r : ℕ} (h : d ≤ r) : counters d ≤ 2*charge (r+2) := by
  have z := (Nat.lt_two_pow_self (n := r+2)).le
  apply cost_le
  intro e he
  simp at he
  rcases he with rfl|rfl <;> constructor <;> apply le_trans _ z <;> dsimp <;> omega

theorem rebuild_bound {ι κ : Type} {idx : ι → ℕ} {v : ι → Ref} {r : ℕ}
    (p : Code ι κ) (s : State) (h : Aligned s.count v idx) (o : κ)
    (hr : s.count + (Stack.lower idx o p).space ≤ r) :
    (rebuildAll (flatten p s v).1 ((flatten p s v).2 o)).2 ≤
      lineFees s.lines s.count + (Stack.lower idx o p).space*charge (r+2) := by
  induction p generalizing s with
  | ret w =>
    rw [Stack.lower,Program.space] at hr
    simp only [flatten,rebuildAll_eq,mapSrc,Stack.lower,Program.space]
    exact Nat.add_le_add le_rfl ((operand_cost h (w o) (by omega) (by omega)).trans
      (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)))
  | gate op a b t ih =>
    rw [Stack.lower,Program.space] at hr ⊢
    let u := push s op (resolve v a) (resolve v b)
    have hu : u.count = s.count+1 := rfl
    have z := ih (idx := Stack.next idx) u h.step o (by omega)
    have x := operand_cost (r := r) h a (by omega) (by omega)
    have y := operand_cost (r := r) h b (by omega) (by omega)
    have c := counters_le (r := r) (d := s.count+1) (by omega)
    rw [flatten]
    apply z.trans
    simp only [u,push,lineFees,Nat.add_sub_cancel,add_mul]
    omega

end GraphCounts.Flat
