import GraphCounts.LargeTail

/-! Explicit polynomial sampling parameters. The offset is encoded by the
pair (n,c), so no signed subtraction is needed on the diagonal. -/
namespace GraphCounts.Mark
open Decode

structure Plan where
  n : ℕ
  c : ℕ
  d : ℕ
  H : ℕ
  δ : ℕ
  B : ℕ
  S : ℕ
  t : ℕ
  x : ℕ

namespace Plan
def make (n c d : ℕ) : Plan :=
  let H := d*c
  let δ := n+d*c
  let B := 32*(H+δ+1)
  let S := d*B+δ
  let t := 32*(S+B+d+δ+c+1)
  ⟨n,c,d,H,δ,B,S,t,64*(t+1)^2⟩

def C (p : Plan) (j : ℕ) := p.x+j
def N (p : Plan) (j : ℕ) := p.n+p.d*(p.C j-p.c)

structure Good (p : Plan) : Prop where
  pos : 0 < p.d
  target : p.c ≤ p.n
  height : p.H = p.d*p.c
  offset : p.δ = p.n+p.d*p.c
  threshold : p.B = 32*(p.H+p.δ+1)
  size : p.S = p.d*p.B+p.δ
  width : p.t = 32*(p.S+p.B+p.d+p.δ+p.c+1)
  start : p.x = 64*(p.t+1)^2

theorem good_make {n c d : ℕ} (hd : 0 < d) (hc : c ≤ n) : Good (make n c d) :=
  ⟨hd,hc,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem width_pow {t v : ℕ} (ht : t = 32*v) (hv : 1 ≤ v) :
    128*(t+1)^3 ≤ 2^t := by
  have he : v < 2^v := Nat.lt_two_pow_self
  have ha : t+1 ≤ 2^5 * 2^v := by omega
  calc
    _ ≤ 2^7 * (2^5 * 2^v)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha _)
    _ = 2^(7+(5+v)*3) := by rw [← pow_add,← pow_mul,← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

variable {p : Plan}
theorem Good.cB (g : Good p) : p.c ≤ p.B := by
  have ha := Nat.mul_le_mul_right p.c g.pos
  rw [g.threshold,g.height]
  nlinarith

theorem Good.BC (g : Good p) (j : ℕ) : p.B ≤ p.C j := by
  unfold C
  nlinarith [g.width,g.start]

theorem Good.diagonal (g : Good p) (j : ℕ) :
    p.n+p.d*p.C j = p.N j+p.d*p.c := by
  have h := Nat.mul_le_mul_left p.d (g.cB.trans (g.BC j))
  rw [N,Nat.mul_sub_left_distrib]
  omega

theorem Good.feasible (g : Good p) (j : ℕ) : p.C j ≤ p.N j := by
  have h := Nat.mul_le_mul_right (p.C j-p.c) g.pos
  change 1 * (p.C j - p.c) ≤ _ at h; rw [one_mul] at h
  unfold N
  have := g.target
  omega

theorem Good.window (g : Good p) (j : ℕ) (hj : j ≤ p.B) :
    Window (p.N j) (p.C j) p.d p.S p.B p.H p.δ p.t := by
  have hw := g.width
  have hs := g.size
  have hx := g.start
  have hδ := g.offset
  have he := g.diagonal j
  have hc : p.C j + 1 ≤ 128*(p.t+1)^2 := by unfold C; nlinarith
  have ht := width_pow hw (by omega)
  have hm : (p.t+1)*(p.C j+1) ≤ 2^p.t := by
    apply le_trans _ ht
    nlinarith only [Nat.mul_le_mul_left (p.t+1) hc]
  refine ⟨g.pos,by omega,by omega,by omega,by omega,by omega,by omega,by omega,
    ?_,?_,?_,by unfold C; omega,g.threshold.ge⟩
  · intro b hb
    have ha := Nat.mul_le_mul_left p.d hb
    unfold sizeAt
    rw [Nat.mul_sub_left_distrib]
    omega
  · nlinarith
  · have hd := Nat.mul_le_mul_right (p.C j) (show p.d ≤ p.t by omega)
    nlinarith

end Plan
end GraphCounts.Mark
