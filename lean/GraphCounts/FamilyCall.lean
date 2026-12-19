import GraphCounts.FamilyCopy

/-! Evaluate one member of an indexed family while preserving both the
outer inputs and the current index. Only the reversed result survives. -/
namespace GraphCounts.While.Batch
open Multi Binary Call
variable {I : Type}

def merge (a b : Data I) : Data I := fun i => a i ++ b i

def base (x y : Word) (w s : Data I) := state false x y w s (blank I)

theorem swap (x y : Word) (w s t : Data I) :
    state true x y w s t = state false x y w t s := by
  funext i; rcases i with (i|⟨b,i⟩)
  · rfl
  · cases b <;> rfl

theorem extend {p : Call.Prog I} {x y a b : Word} {u v : Data I} {k : ℕ}
    (h : Within p (frame x y u) (frame a b v) k) (s : Data I) :
    Within ((Space.left (Call.Port I) (Bool × I)).lift p) (base x y u s) (base a b v s) k := by
  obtain ⟨i,e,c⟩ := h
  exact ⟨i,Space.run_left e _,c⟩

variable [Fintype I]

def duplicate : Prog I := .seq (pass false) (pass true)

theorem duplicate_exec (x y : Word) (w s : Data I) (r : ℕ) (h : Fits s r) :
    Within duplicate (base x y w s) (base x y (merge s w) s) (4*r+3) := by
  let t := combine s (blank I)
  have e : Fits t r := by
    intro i
    simpa [t,combine,blank] using h i
  have u (a : Data I) : combine t a = merge s a := by
    funext i; simp [combine,t,blank,merge]
  have v : merge s (blank I) = s := by funext i; simp [merge,blank]
  have a := pass_exec false x y w s (blank I) r h
  have b := pass_exec true x y w t (blank I) r e
  simp only [if_true,swap,u,v] at b
  rw [show 4*r+3 = 1+(2*r+1)+(2*r+1) by omega]
  exact a.seq b

def invoke (p : Code I Bool) (src : I → Option Bool) (o : I) : Prog I :=
  let l := Space.left (Call.Port I) (Bool × I)
  .seq (l.lift (setup src)) (.seq duplicate
    (l.lift (.seq ((Space.right Bool I).lift p) (clear o))))

def ready (n : ℕ) (s : Data I) (y : Word) := base (unary n) y (blank I) s

theorem invoke_exec (p : Code I Bool) (src : I → Option Bool) (o : I)
    (n r t : ℕ) (s v : Data I) (hs : Fits s r) (hn : n ≤ r)
    (h : Within p (merge s (unaryData src n)) v t) :
    Within (invoke p src o) (ready n s []) (ready n s (v o).reverse)
      (12*r+3*t+10) := by
  obtain ⟨k,e,b⟩ := h
  have f : Fits (merge s (unaryData src n)) (2*r) := by
    intro i
    rw [merge,List.length_append]
    have := unary_fits src n i
    have := hs i
    omega
  have c := clear_exec o (unary n) [] v (2*r+k) (e.fits f)
  rw [List.append_nil] at c
  have d := (run e (unary n) []).within.seq c
  exact ((extend (setup_exec src n).within s).seq
    ((duplicate_exec _ _ _ _ r hs).seq (extend d s))).weaken (by omega)

end GraphCounts.While.Batch
