import GraphCounts.OrderCharge

/-! A completed cache contains the children of all its keys. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open BulkDP

def Keeps (M N : Cache) := ∀ q : OnePass.Key, q ∈ M → q ∈ N

def Done (M : Cache) (J : List ℕ) (s : ℕ) (G : List ℕ) :=
  J ≠ [] → (J,s,G) ∈ M

def childDone (M : Cache) (i : ℕ) (I : List ℕ) (s : ℕ) (G : List ℕ) (r : ℕ) :=
  Done M I (s-i*r) (trim (s-i*r) I (jump i r I G.tail))

def Closed (M : Cache) :=
  ∀ i I s G, (i::I,s,G) ∈ M → ∀ r ≤ s/i, childDone M i I s G r

variable {M N : Cache} {i s r : ℕ} {I G : List ℕ}

theorem keep_child (h : Keeps M N) (d : childDone M i I s G r) :
    childDone N i I s G r := fun e => h _ (d e)

theorem close_insert (a : Closed M) (b : ∀ r ≤ s/i, childDone M i I s G r) (x : ℕ) :
    Closed (M.insert (i::I,s,G) x) := by
  have h : Keeps M (M.insert (i::I,s,G) x) :=
    fun _ u => Std.HashMap.mem_insert.mpr (.inr u)
  intro j J t F v r l
  apply keep_child h
  rcases Std.HashMap.mem_insert.mp v with y|y
  · have z := beq_iff_eq.mp y
    simp only [Prod.mk.injEq,List.cons.injEq] at z
    rcases z with ⟨⟨rfl,rfl⟩,rfl,rfl⟩
    exact b r l
  · exact a j J t F y r l

theorem sum_closed (m : ℕ) {f : ℕ → Job}
    (v : ∀ r M, Closed M → Keeps M (f r M).2 ∧ Closed (f r M).2 ∧
      childDone (f r M).2 i I s G r) (k : ℕ) (h : Closed M) :
    let N := (sumJobs m f k M).2
    Keeps M N ∧ Closed N ∧ ∀ r < k, childDone N i I s G r := by
  induction k with
  | zero => exact ⟨fun _ a => a,h,fun _ a => (Nat.not_lt_zero _ a).elim⟩
  | succ k ih =>
    obtain ⟨a,b,c⟩ := ih
    obtain ⟨u,t,d⟩ := v k _ b
    refine ⟨fun q e => u q (a q e),t,?_⟩
    intro r hr
    rcases (Nat.le_of_lt_succ hr).eq_or_lt with rfl|l
    · exact d
    · exact keep_child u (c r l)

theorem visit_closed (m : ℕ) (J : List ℕ) (s : ℕ) (G : List ℕ) (M : Cache) (h : Closed M) :
    let N := (visit m J s G M).2
    Keeps M N ∧ Closed N ∧ Done N J s G := by
  induction J generalizing s G M with
  | nil => exact ⟨fun _ a => a,h,fun e => (e rfl).elim⟩
  | cons i I ih =>
    rw [visit]
    let f := branch m i I s G
    change let N := (remember (i::I,s,G) (sumJobs m f (s/i+1)) M).2
           Keeps M N ∧ Closed N ∧ Done N (i::I) s G
    rw [remember]
    cases e : M[(i::I,s,G)]? with
    | some x =>
      exact ⟨fun _ a => a,h,fun _ => Std.HashMap.mem_iff_isSome_getElem?.mpr (by simp [e])⟩
    | none =>
      obtain ⟨a,b,c⟩ := sum_closed m (f := f) (i := i) (I := I) (s := s) (G := G)
        (fun r N hn => ih _ _ N hn) (s/i+1) h
      exact ⟨fun q hq => Std.HashMap.mem_insert.mpr (.inr (a q hq)),
        close_insert b (fun r hr => c r (Nat.lt_succ_of_le hr)) _,
        fun _ => Std.HashMap.mem_insert.mpr (.inl (by simp))⟩

theorem evaluate_closed (n m : ℕ) :
    Closed (evaluate n m).2 ∧ Done (evaluate n m).2 (OnePass.order n) n
      ((OnePass.order n).map (fun _ => 0)) :=
  (visit_closed m _ _ _ ∅ (fun _ _ _ _ h => (Std.HashMap.not_mem_empty h).elim)).2

end GraphCounts.BitLayer.OnePass.Cut
