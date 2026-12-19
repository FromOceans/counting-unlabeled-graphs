import GraphCounts.WhileWiring

/-! Upper bounds for structured programs. Every bound includes the
dispatch of the enclosing sequence, test or loop. -/
namespace GraphCounts.While
open Multi
variable {I A : Type} {p q : Code I A} {s t u : Stacks I A} {n m l : ℕ} {b : Test I A}

def Within (p : Code I A) (s t : Stacks I A) (n : ℕ) :=
  ∃ k, Exec p s t k ∧ k ≤ n

theorem Exec.within (h : Exec p s t n) : Within p s t n := ⟨n,h,le_rfl⟩

theorem Within.weaken (h : Within p s t n) (e : n ≤ m) : Within p s t m := by
  obtain ⟨k,a,c⟩ := h
  exact ⟨k,a,c.trans e⟩

theorem Within.seq (a : Within p s t n) (c : Within q t u m) :
    Within (.seq p q) s u (1+n+m) := by
  obtain ⟨i,e,f⟩ := a
  obtain ⟨j,g,h⟩ := c
  exact ⟨_,Exec.seq e g,by omega⟩

theorem Within.yes (e : b (column s 0) = true) (a : Within p s t n) :
    Within (.branch b p q) s t (1+n) := by
  obtain ⟨i,g,h⟩ := a
  exact ⟨_,Exec.yes e g,by omega⟩

theorem Within.no (e : b (column s 0) = false) (a : Within q s t n) :
    Within (.branch b p q) s t (1+n) := by
  obtain ⟨i,g,h⟩ := a
  exact ⟨_,Exec.no e g,by omega⟩

theorem Within.more (e : b (column s 0) = true) (a : Within p s t n)
    (c : Within (.loop b p) t u m) : Within (.loop b p) s u (1+n+m) := by
  obtain ⟨i,f,g⟩ := a
  obtain ⟨j,h,r⟩ := c
  exact ⟨_,Exec.more e f h,by omega⟩

theorem Within.call {J : Type} (w : Wiring I J) {v z : Stacks J A}
    (h : Within p s t n) (hv : v ∘ w.pick = s) (hz : w.fill v t = z) :
    Within (w.lift p) v z n := by
  obtain ⟨i,e,f⟩ := h
  exact ⟨i,w.call e hv hz,f⟩

end GraphCounts.While
