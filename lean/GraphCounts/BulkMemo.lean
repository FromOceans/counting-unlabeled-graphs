import GraphCounts.BulkCorrespondence

namespace GraphCounts.BitLayer.BulkDP
open Finset

abbrev Key := List ℕ × ℕ × ℕ × ℕ × List ℕ
abbrev Cache := Std.HashMap Key ℕ
abbrev Job := Cache → ℕ × Cache

def expected (q : Key) := solve q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2
def Sound (M : Cache) := ∀ q x, M[q]? = some x → x = expected q
def Gives (f : Job) (n : ℕ) := ∀ M, Sound M → (f M).1 = n ∧ Sound (f M).2

theorem fresh : Sound ∅ := by simp [Sound]

theorem save {M : Cache} (h : Sound M) {n : ℕ} {q : Key} (e : n = expected q) :
    Sound (M.insert q n) := by
  intro p x v
  rw [Std.HashMap.getElem?_insert] at v
  split at v
  · next u =>
    rw [← beq_iff_eq.mp u,← Option.some.inj v,e]
  · exact h _ _ v

def memoize (q : Key) (f : Job) (M : Cache) : ℕ × Cache :=
  match M[q]? with
  | some x => (x,M)
  | none =>
    let r := f M
    (r.1,r.2.insert q r.1)

theorem memoize_ok (q : Key) {f : Job} (h : Gives f (expected q)) :
    Gives (memoize q f) (expected q) := by
  intro M e
  rw [memoize]
  split
  · next a => exact ⟨e _ _ a,e⟩
  · exact ⟨(h M e).1,save (h M e).2 (h M e).1⟩

def series (f : ℕ → Job) : ℕ → Job
  | 0 => fun M => (0,M)
  | j+1 => fun M =>
    let p := series f j M
    let r := f j p.2
    (p.1+r.1,r.2)

theorem series_ok (n : ℕ) {f : ℕ → Job} {w : ℕ → ℕ} (h : ∀ b, Gives (f b) (w b)) :
    Gives (series f n) (∑ b ∈ range n, w b) := by
  induction n with
  | zero => intro M e; simpa [series] using e
  | succ n ih =>
    intro M e
    have p := ih M e
    have r := h n _ p.2
    rw [series,sum_range_succ]
    exact ⟨congrArg₂ (· + ·) p.1 r.1,r.2⟩

end GraphCounts.BitLayer.BulkDP
