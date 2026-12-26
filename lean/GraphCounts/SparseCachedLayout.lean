import GraphCounts.SparseCachedBand

namespace GraphCounts.BitLayer.Sparse.Fast

structure Packed where
  stop : ℕ
  plan : Plan
  output : (ℕ → ℕ) → Saved (ℕ → ℕ)

def unpack (p : Packed) : Layout := ⟨p.stop,p.plan,fun r => (p.output r).get⟩

def extend (F : Frame) (d u t : ℕ) (p : Packed) : Packed :=
  let S := F.active (2*d) u (u+t)
  let q := placement S d u t p.stop
  ⟨p.stop+q.1,p.plan.join q.2,fun r => update F (2*d) u t p.stop (p.output r).get r⟩

theorem extend_eq (F : Frame) (d u t : ℕ) (p : Packed) :
    unpack (extend F d u t p) = F.extend d u t (unpack p) := by
  simp only [unpack,extend,placement_eq,update_eq,Frame.extend]

def bands (F : Frame) (d start : ℕ) : ℕ → Packed
  | 0 => ⟨start,Plan.empty,fun _ => ⟨F.initialRow,2*d+1⟩⟩
  | h+1 =>
    let u := F.prior (2*d) (h+1)
    extend F d u (h+1-u) (bands F d start u)
termination_by h => h
decreasing_by exact Frame.prior_lt _ _ _

theorem bands_eq (F : Frame) (d start h : ℕ) : unpack (bands F d start h) = F.layout d start h := by
  induction h using Nat.strong_induction_on with
  | h h ih =>
    cases h with
    | zero => rw [bands,Frame.layout]; rfl
    | succ h =>
      rw [bands,Frame.layout]
      simp only [extend_eq,ih _ (Frame.prior_lt _ _ _)]

@[noinline] def freeze (n : ℕ) (f : ℕ → ℕ) : Saved (ℕ → ℕ) :=
  let a := Array.ofFn fun i : Fin n => f i.val
  ⟨fun k => if h : k < n then a[k]'(by simp [a,h]) else f k,n⟩

theorem freeze_eq (n : ℕ) (f : ℕ → ℕ) : (freeze n f).get = f := by
  funext k
  simp [freeze]

def atOrder (B : ℕ → ℕ) (d start : ℕ) : Packed :=
  let a := endpoints B d
  let c := freeze (2*d+1)
  let F : Frame := ⟨(c a.lo).get,(c a.hi).get,(c a.base).get,(c a.low).get⟩
  bands F d start (F.top (2*d))

theorem atOrder_eq (B : ℕ → ℕ) (d start : ℕ) :
    unpack (atOrder B d start) = layerAt B d start := by
  simp only [atOrder,freeze_eq,bands_eq,layerAt]

structure Book where
  stop : ℕ
  plan : Plan
  data : ℕ → (ℕ → ℕ) → Saved (ℕ → ℕ)

def book (B : ℕ → ℕ) : ℕ → Book
  | 0 => ⟨(atOrder B 0 64).stop,Plan.empty,fun _ _ => ⟨fun _ => 0,0⟩⟩
  | n+1 =>
    let old := book B n
    let p := atOrder B (n+1) (max (64*(n+2)^2) old.stop)
    ⟨p.stop,old.plan.join p.plan,fun d => if d = n+1 then p.output else old.data d⟩

theorem book_eq (B : ℕ → ℕ) (n : ℕ) :
    (book B n).stop = (layer B n).stop ∧
    (book B n).plan = prefixPlan B n ∧
    ∀ d, 1 ≤ d → d ≤ n → ∀ r, ((book B n).data d r).get = (layer B d).output r := by
  induction n with
  | zero =>
    rw [book,layer,origin,prefixPlan]
    exact ⟨congrArg Layout.stop (atOrder_eq B 0 64),rfl,fun _ h k => by omega⟩
  | succ n ih =>
    obtain ⟨u,v,w⟩ := ih
    have e : unpack (atOrder B (n+1) (max (64*(n+2)^2) (book B n).stop)) = layer B (n+1) := by
      rw [atOrder_eq,u]
      unfold layer
      rw [origin]
    rw [book,prefixPlan]
    refine ⟨congrArg Layout.stop e,?_,?_⟩
    · exact congrArg₂ Plan.join v (congrArg Layout.plan e)
    intro d hd hi r
    dsimp only
    split
    · next a =>
      subst d
      exact congrFun (congrArg Layout.output e) r
    · exact w _ hd (by omega) r

end GraphCounts.BitLayer.Sparse.Fast
