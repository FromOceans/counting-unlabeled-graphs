import GraphCounts.EmitTrace

/-! Forward differences consist of contiguous subtraction instructions.
The output locations are the starting depth plus the column index. -/
namespace GraphCounts.Flat
open Binary Register Arithmetic

def pieces (n : ℕ) (f : ℕ → Word) := (List.ofFn (fun i : Fin n => f i.val)).flatten

theorem pieces_zero (f : ℕ → Word) : pieces 0 f = [] := by simp [pieces]

theorem pieces_last (n : ℕ) (f : ℕ → Word) :
    pieces (n+1) f = pieces n f ++ f n := by
  rw [pieces,List.ofFn_succ']
  simp [pieces]

theorem pieces_first (n : ℕ) (f : ℕ → Word) :
    pieces (n+1) f = f 0 ++ pieces n (fun i => f (i+1)) := by
  rw [pieces,List.ofFn_succ,List.flatten_cons]
  rfl

theorem pieces_congr {n : ℕ} {f g : ℕ → Word} (e : ∀ i < n, f i = g i) :
    pieces n f = pieces n g := by
  have h : (fun i : Fin n => f i.val) = (fun i : Fin n => g i.val) :=
    funext fun i => e i.val i.isLt
  rw [pieces,pieces,h]

variable {ι : Type}

theorem Emits.get (i : ι) (d : ℕ) (v : ι → Ref) :
    Emits (Code.get i) d v [] d (fun _ => v i) := Emits.ret _ _ _

theorem Emits.lit (x d : ℕ) (v : ι → Ref) :
    Emits (Code.lit x) d v [] d (fun _ => .imm x) := Emits.ret _ _ _

theorem Emits.tab {n : ℕ} (f : Fin n → Code ι Unit) (d : ℕ) (v : ι → Ref)
    (w : ℕ → Word) (h : ∀ i : Fin n,
      Emits (f i) (d+i.val) v (w i.val) (d+i.val+1) (fun _ => .result (d+i.val))) :
    Emits (Code.tab n f) d v (pieces n w) (d+n) (fun i => .result (d+i.val)) := by
  induction n generalizing d w with
  | zero =>
    rw [pieces_zero,Code.tab]
    have e := Emits.ret (Fin.elim0 : Fin 0 → Src ι) d v
    convert e using 1
  | succ n ih =>
    have b := ih (fun i => f i.succ) (d+1) (fun i => w (i+1)) (fun i => by
      rw [show d+1+i.val = d+i.succ.val by simp; omega]
      exact h i.succ)
    rw [pieces_first,Code.tab,show d+(n+1) = d+1+n by omega]
    have a : Emits (f 0) d v (w 0) (d+1) (fun _ => .result d) := h 0
    have z := (a.pair b).post
      (Fin.cases (.slot (.inl ())) (fun i : Fin n => .slot (.inr i)))
    convert z using 1
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      change Ref.result (d+(i.val+1)) = Ref.result (d+1+i.val)
      congr 1; omega

def diffBits (k d : ℕ) (v : ℕ → Ref) :=
  pieces k (fun i => instruction (d+i) .sub (v (i+1)) (v i))

theorem forward_emit (k d : ℕ) (v : ℕ → Ref) :
    Emits (Code.forward k) d (fun i => v i.val) (diffBits k d v) (d+k)
      (fun i => .result (d+i.val)) := by
  apply Emits.tab
  intro i
  exact (Emits.get i.succ _ _).bin (Emits.get i.castSucc _ _) .sub

end GraphCounts.Flat
