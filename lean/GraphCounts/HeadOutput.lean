import GraphCounts.HeadLoop
import GraphCounts.RowRipple

/-! Extract the output track at head position zero. The semantic tape
contract rules out both missing payload bits and an infinite nonblank tail. -/
namespace GraphCounts.While.Head
open Multi Binary
variable {A Q : Type} (M : Transducer A Q)
noncomputable section
open scoped Classical

theorem filter_eq (s : List A) (x : Word)
    (h : ∀ i, M.output (read (blank M) s i) = x[i]?) :
    s.filterMap M.output = x := by
  induction s generalizing x with
  | nil =>
    have b := h x.length
    simp [read] at b
    have e := h 0
    cases x <;> simp_all [read]
  | cons a s ih =>
    have e : M.output a = x[0]? := h 0
    have t := ih x.tail (fun i => by rw [List.getElem?_tail]; exact h (i+1))
    cases x <;> simp [e,t] at *

def extend (a : A) (o : Word) := applyAction (Row.save (M.output a)) o

theorem extend_eq (a : A) (s : List A) (o : Word) :
    ((a::s).filterMap M.output).reverse ++ o =
      (s.filterMap M.output).reverse ++ extend M a o := by
  cases e : M.output a <;> simp [extend,Row.save,applyAction,e]

def pushHead : Act (Port A Q) Bool := fun w i => match i with
  | .out => Row.save (M.output (control (M.start,blank M) w).2)
  | _ => .idle

def pushNext : Act (Port A Q) Bool := fun w i => match i with
  | .r _ => .pop
  | .out => Row.save (M.output (top (blank M) (fun x => w (.r x))))
  | _ => .idle

def more : Test (Port A Q) Bool := fun w => (w (.r (blank M))).isSome

def extract : Code (Port A Q) Bool :=
  .seq (.act (pushHead M)) (.loop (more M) (.act (pushNext M)))

theorem pushHead_exec (z : Local A Q) :
    Exec (.act (pushHead M)) (bank z []) (bank z (extend M z.cur [])) 1 := by
  convert Exec.act (pushHead M) (bank z []) using 1
  funext i
  cases i with
  | out => simp only [update,pushHead,control_eq,bank,extend]
  | _ => rfl

theorem pushNext_exec (l : List A) (c a : A) (s : List A) (q : Q) (o : Word) :
    Exec (.act (pushNext M)) (bank ⟨l,c,a::s,q⟩ o)
      (bank ⟨l,c,s,q⟩ (extend M a o)) 1 := by
  convert Exec.act (pushNext M) (bank ⟨l,c,a::s,q⟩ o) using 1
  funext i
  cases i with
  | out =>
    have h : top (blank M) (fun x => column (bank ⟨l,c,a::s,q⟩ o) 0 (.r x)) = a :=
      top_eq _ (a::s)
    simp only [update,pushNext,h,bank,extend]
  | _ => rfl

theorem extract_tail (l : List A) (c : A) (s : List A) (q : Q) (o : Word) :
    Exec (.loop (more M) (.act (pushNext M))) (bank ⟨l,c,s,q⟩ o)
      (bank ⟨l,c,[],q⟩ ((s.filterMap M.output).reverse ++ o)) (2*s.length+1) := by
  induction s generalizing o with
  | nil => exact Exec.stop (by rfl)
  | cons a s ih =>
    rw [extend_eq,List.length_cons,show 2*(s.length+1)+1 = 1+1+(2*s.length+1) by omega]
    exact Exec.more (by rfl) (pushNext_exec M l c a s q o) (ih _)

theorem extract_exec (z : Local A Q) (x : Word) (a : (decode (blank M) z).head = 0)
    (h : ∀ i, M.output ((decode (blank M) z).tape i) = x[i]?) :
    Exec (extract M) (bank z []) (bank {z with right := []} x.reverse) (2*z.right.length+3) := by
  have l : z.left = [] := List.length_eq_zero_iff.mp a
  simp only [decode,l,List.reverse_nil,List.nil_append] at h
  have e := extend_eq M z.cur z.right []
  rw [filter_eq M _ x h,List.append_nil] at e
  rw [e,show 2*z.right.length+3 = 1+1+(2*z.right.length+1) by omega]
  exact Exec.seq (pushHead_exec M z) (extract_tail M _ _ _ _ _)

end
end GraphCounts.While.Head
