import GraphCounts.OrderMemory

/-! Account for each cache miss with an arbitrary key-dependent cost.
The recurrence uses the exact caches supplied to successive children.
No child can insert the key of a pending ancestor. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset BulkDP Decode
abbrev Price := OnePass.Key → ℕ

def ledger (w : Price) (M : Cache) := ∑ q ∈ M.keys.toFinset, w q

theorem ledger_insert (w : Price) (M : Cache) (q : OnePass.Key) (x : ℕ) (h : q ∉ M) :
    ledger w (M.insert q x) = ledger w M + w q := by
  have e : (M.insert q x).keys.toFinset = insert q M.keys.toFinset := by
    ext r
    simp only [List.mem_toFinset,Std.HashMap.mem_keys,Std.HashMap.mem_insert,
      beq_iff_eq,mem_insert]
    rw [eq_comm (a := q)]
  unfold ledger
  rw [e,sum_insert (by simpa [Std.HashMap.mem_keys] using h),add_comm]

def Account (w : Price) (d : ℕ) (M N : Cache) (c : ℕ) :=
  ledger w N = ledger w M + c ∧
  ∀ q : OnePass.Key, d < q.1.length → q ∉ M → q ∉ N

def sumCharge (m : ℕ) (f : ℕ → Job) (cost : ℕ → Cache → ℕ) : ℕ → Cache → ℕ
  | 0,_ => 0
  | k+1,M => sumCharge m f cost k M + cost k (sumJobs m f k M).2

theorem sum_account {m d : ℕ} {w : Price} {f : ℕ → Job} {cost : ℕ → Cache → ℕ}
    (a : ∀ r M, Account w d M (f r M).2 (cost r M)) (k : ℕ) (M : Cache) :
    Account w d M (sumJobs m f k M).2 (sumCharge m f cost k M) := by
  induction k with
  | zero => exact ⟨by simp [sumJobs,sumCharge],fun _ _ h => h⟩
  | succ k ih =>
    obtain ⟨u,v⟩ := a k (sumJobs m f k M).2
    refine ⟨?_,fun q h e => v q h (ih.2 q h e)⟩
    simp only [sumJobs,sumCharge,u,ih.1,add_assoc]

def branch (m i : ℕ) (I : List ℕ) (s : ℕ) (G : List ℕ) (r : ℕ) : Job := fun M =>
  let t := s-i*r
  let v := visit m I t (trim t I (jump i r I G.tail)) M
  let c := factor s i r * 2^(U i r + r*G.headD 0)
  (c*v.1%m,v.2)

def charge (w : Price) (m : ℕ) : List ℕ → ℕ → List ℕ → Cache → ℕ
  | [],_,_,_ => 0
  | i::I,s,G,M =>
    match M[(i::I,s,G)]? with
    | some _ => 0
    | none => sumCharge m (branch m i I s G) (fun r =>
        charge w m I (s-i*r) (trim (s-i*r) I (jump i r I G.tail))) (s/i+1) M +
        w (i::I,s,G)

theorem visit_account (w : Price) (m : ℕ) (J : List ℕ) (s : ℕ) (G : List ℕ) (M : Cache) :
    Account w J.length M (visit m J s G M).2 (charge w m J s G M) := by
  induction J generalizing s G M with
  | nil => exact ⟨by simp [visit,charge],fun _ _ h => h⟩
  | cons i I ih =>
    rw [visit]
    change Account w (i::I).length M
      (remember (i::I,s,G) (sumJobs m (branch m i I s G) (s/i+1)) M).2 _
    rw [remember,charge]
    cases e : M[(i::I,s,G)]? with
    | some x => exact ⟨by simp,fun _ _ h => h⟩
    | none =>
      let f := branch m i I s G
      let g := fun r => charge w m I (s-i*r) (trim (s-i*r) I (jump i r I G.tail))
      have a := sum_account (m := m) (w := w) (d := I.length) (f := f) (cost := g)
        (fun r N => ih _ _ N) (s/i+1) M
      have b := a.2 (i::I,s,G) (by simp) (by simp [Std.HashMap.mem_iff_isSome_getElem?,e])
      constructor
      · dsimp only
        rw [ledger_insert _ _ _ _ b,a.1,add_assoc]
      · intro q h hq z
        rcases Std.HashMap.mem_insert.mp z with v|v
        · have r := beq_iff_eq.mp v
          subst q
          simp at h
        · exact a.2 q (by simp at h; omega) hq v

end GraphCounts.BitLayer.OnePass.Cut
