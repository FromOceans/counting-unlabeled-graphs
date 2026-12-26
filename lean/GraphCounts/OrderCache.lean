import GraphCounts.OrderPrune

/-! Zero modulus denotes exact arithmetic. A cache is shared by all
branches for one fixed modulus. -/
namespace GraphCounts.BitLayer.OnePass
open Finset

abbrev Key := List ℕ × ℕ × List ℕ
abbrev Cache := Std.HashMap Key ℕ
abbrev Job := Cache → ℕ × Cache
def expected (q : Key) := solve q.1 q.2.1 q.2.2
def Sound (m : ℕ) (M : Cache) := ∀ q x, M[q]? = some x → x = expected q % m
def Gives (m : ℕ) (f : Job) (n : ℕ) := ∀ M, Sound m M → (f M).1 = n % m ∧ Sound m (f M).2

variable {m : ℕ}

theorem fresh (m : ℕ) : Sound m ∅ := by simp [Sound]

def remember (q : Key) (f : Job) (M : Cache) : ℕ × Cache :=
  match M[q]? with
  | some x => (x,M)
  | none =>
    let p := f M
    (p.1,p.2.insert q p.1)

theorem remember_ok (q : Key) {f : Job} (h : Gives m f (expected q)) :
    Gives m (remember q f) (expected q) := by
  intro M e
  rw [remember]
  split
  · next a => exact ⟨e _ _ a,e⟩
  · obtain ⟨v,t⟩ := h M e
    refine ⟨v,?_⟩
    intro p x u
    dsimp only at u
    rw [Std.HashMap.getElem?_insert] at u
    split at u
    · next a => rw [← beq_iff_eq.mp a,← Option.some.inj u,v]
    · exact t _ _ u

def sumJobs (m : ℕ) (f : ℕ → Job) : ℕ → Job
  | 0 => fun M => (0,M)
  | r+1 => fun M =>
    let u := sumJobs m f r M
    let v := f r u.2
    ((u.1+v.1)%m,v.2)

theorem sumJobs_ok (n : ℕ) {f : ℕ → Job} {w : ℕ → ℕ} (h : ∀ b, Gives m (f b) (w b)) :
    Gives m (sumJobs m f n) (∑ b ∈ range n, w b) := by
  induction n with
  | zero => intro M e; simpa [sumJobs] using e
  | succ n ih =>
    intro M e
    obtain ⟨a,b⟩ := ih M e
    obtain ⟨c,d⟩ := h n _ b
    rw [sumJobs,sum_range_succ,Nat.add_mod]
    exact ⟨congrArg (· % m) (congrArg₂ (· + ·) a c),d⟩

end GraphCounts.BitLayer.OnePass
