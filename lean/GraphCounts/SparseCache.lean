import GraphCounts.SparseTotal

/-! A strict, array-backed implementation. It stores the current matrix,
the representative and the positions of past requests. -/
namespace GraphCounts.BitLayer.Sparse.Fast

variable {D t : ℕ}

abbrev Stored (D t : ℕ) := Vector (RingAt t) (D+1)

def storeVec (v : Vec D t) : Stored D t := Vector.ofFn v
def readVec (v : Stored D t) : Vec D t := fun i => v[i.val]

theorem vec_eq (v : Vec D t) : readVec (storeVec v) = v := by
  funext i
  simp [readVec,storeVec]

def matrix (g : Fin (D+1) → Vec D t) : Vector (Stored D t) (D+1) :=
  Vector.ofFn (fun i => storeVec (g i))

def readMatrix (v : Vector (Stored D t) (D+1)) (i : Fin (D+1)) := readVec v[i.val]

theorem matrix_eq (g : Fin (D+1) → Vec D t) : readMatrix (matrix g) = g := by
  funext i
  simp [readMatrix,matrix,vec_eq]

def coeffs (D t N : ℕ) : Stored D t := storeVec fun i => (Nat.fast_choose N i.val : RingAt t)

def dot (a : Vec D t) : Vec D t →+ RingAt t where
  toFun x := ∑ i, a i * x i
  map_zero' := by simp
  map_add' _ _ := by simp [mul_add,Finset.sum_add_distrib]

theorem dot_eq (D t N : ℕ) : dot (readVec (coeffs D t N)) = pascal D t N := by
  rw [coeffs,vec_eq]
  rfl

structure State (D t : ℕ) where
  mat : Vector (Stored D t) (D+1)
  vec : Stored D t
  trace : ℕ → Option (Fin t)

def State.basis (s : State D t) := readMatrix s.mat
def State.value (s : State D t) := readVec s.vec

@[noinline] def move (old : State D t) (f : Vec D t →+ RingAt t) (o : RingAt t)
    (n r : ℕ) (hit : Option (Fin t × Fin (D+1))) : State D t :=
  match hit with
  | none => ⟨old.mat,old.vec,fun i => if i = n then none else old.trace i⟩
  | some (j,p) =>
    let g := matrix (step old.basis (rowAt f j) p)
    let y := storeVec (answer j.val old.value (old.basis p) (reduceAt j (f old.value + o)) r)
    ⟨g,y,fun i => if i = n then some j else old.trace i⟩

def sweep (z : Fin (D+1) → ℕ) (t start : ℕ) (x : Vec D t) (offset : ℕ → RingAt t)
    (r : ℕ → ℕ) : ℕ → State D t
  | 0 => ⟨matrix (diagonal t z),storeVec x,fun _ => none⟩
  | n+1 =>
    let old := sweep z t start x offset r n
    let f := dot (readVec (coeffs D t (start+n)))
    let is := List.finRange (D+1)
    move old f (offset n) n (r n) (pick is old.basis f)

theorem sweep_ok (z : Fin (D+1) → ℕ) (t start : ℕ) (x : Vec D t)
    (offset : ℕ → RingAt t) (r : ℕ → ℕ) (n : ℕ) :
    let s := sweep z t start x offset r n
    s.basis = basis (List.finRange (D+1)) (diagonal t z) (rows D t start) n ∧
    s.value = decode (List.finRange (D+1)) (diagonal t z) (rows D t start)
      offset x (fun i _ => r i) n ∧
    ∀ i < n, s.trace i = ask z t start i := by
  induction n with
  | zero => simp [sweep,basis,decode,State.basis,State.value,matrix_eq,vec_eq]
  | succ n ih =>
    obtain ⟨hg,hx,ht⟩ := ih
    let old := sweep z t start x offset r n
    let f := rows D t start n
    have H : dot (readVec (coeffs D t (start+n))) = f := dot_eq _ _ _
    change old.basis = _ at hg
    change old.value = _ at hx
    rw [sweep]
    simp only [H,basis,decode,← hg,← hx,advance,readRow]
    dsimp only [old,f] at hg hx ⊢
    cases e : pick (List.finRange (D+1)) (sweep z t start x offset r n).basis (rows D t start n) with
    | none =>
      refine ⟨rfl,rfl,?_⟩
      intro i hi
      by_cases a : i = n
      · subst i
        simp only [move,↓reduceIte,ask,request,← hg,e,Option.map_none]
      · simpa only [move,if_neg a] using ht i (by omega)
    | some jp =>
      obtain ⟨j,p⟩ := jp
      refine ⟨matrix_eq _,vec_eq _,?_⟩
      intro i hi
      by_cases a : i = n
      · subst i
        simp only [move,↓reduceIte,ask,request,← hg,e,Option.map_some]
      · simpa only [move,if_neg a] using ht i (by omega)

end GraphCounts.BitLayer.Sparse.Fast
