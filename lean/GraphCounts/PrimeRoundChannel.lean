import GraphCounts.PrimeRoundBag

/-! A channel refers to one side of one ancestor cut. At a fixed mass
the vector on this channel can be recovered from a small smooth bag. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


structure Channel where
  p : ℕ
  c : ℕ
  a : ℕ
  f : ℕ → ℕ

def Channel.ok (d : Channel) (S : ℕ) (t : SplitTree) :=
  0 < d.p ∧ d.p ≤ d.a*d.c ∧ ∀ i ∈ labels t, Fits S d.p d.c d.f i

def highChannel (g p : ℕ) : Channel := ⟨p,g*p,1,highPart g p⟩
def lowChannel (g p : ℕ) : Channel := ⟨p,g,p,lowPart g⟩

def sent (S u Q : ℕ) (x : ℕ → ℕ) (t : SplitTree) (d : Channel) :=
  lowVector S x u Q d.a d.f t

def units (S u Q : ℕ) (x : ℕ → ℕ) (t : SplitTree) (d : Channel) : Point S :=
  fun i => sent S u Q x t d i / stepSize Q d.a (nodeMass x u t)

variable {S u Q B : ℕ} {d : Channel} {t : SplitTree}

theorem sent_exact (S u Q : ℕ) (x : ℕ → ℕ) (t : SplitTree) (d : Channel) (i : Fin S) :
    stepSize Q d.a (nodeMass x u t) * units S u Q x t d i = sent S u Q x t d i := by
  apply Nat.mul_div_cancel'
  cases t <;> simp only [sent,lowVector,approxCount,downStep] <;> exact dvd_mul_left _ _

theorem step_budget (y : 0 < Q) (a B : ℕ) : a*B ≤ 2*Q*stepSize Q a B := by
  have k : a*B/Q+1 ≤ 2*stepSize Q a B := by unfold stepSize; omega
  apply (Nat.lt_mul_div_succ _ y).le.trans
  rw [mul_comm 2,mul_assoc]
  exact Nat.mul_le_mul_left Q k

theorem units_charge (h : d.ok S t) (v : 0 < u) (y : 0 < Q) (x : ℕ → ℕ) :
    d.p * phiCharge (units S u Q x t d) ≤ 2*Q := by
  let s := stepSize Q d.a (nodeMass x u t)
  have k : s * phiCharge (units S u Q x t d) ≤ phiCharge (rawVector S x d.f t) := by
    rw [phiCharge,phiCharge,mul_sum]
    apply sum_le_sum
    intro i _
    rw [mul_left_comm,show s * _ = _ from sent_exact S u Q x t d i]
    exact Nat.mul_le_mul_left _ (approx_bounds x u Q d.a (divisorInput d.f (i.val+1)) t).1
  apply Nat.le_of_mul_le_mul_right _ (show 0 < s by unfold s stepSize; omega)
  rw [mul_assoc,mul_comm _ s]
  apply (Nat.mul_le_mul h.2.1 k).trans
  rw [mul_assoc]
  exact (Nat.mul_le_mul_left _ (raw_charge h.2.2 x v)).trans (step_budget y _ _)

def channelOptions (S Q B : ℕ) (d : Channel) : Finset (Point S) :=
  (smoothBags ((S.size+1)*(2*Q)) d.p d.p).image fun R i =>
    stepSize Q d.a B * R.count (i.val+1)

theorem sent_mem (h : d.ok S t) (v : 0 < u) (y : 0 < Q) (x : ℕ → ℕ) :
    sent S u Q x t d ∈ channelOptions S Q (nodeMass x u t) d := by
  refine mem_image.mpr ⟨vectorBag (units S u Q x t d),
    vector_smooth h.1 (units_charge h v y x) ?_,?_⟩
  · intro i a
    apply raw_smooth h.2.2 x i
    exact (a.trans_le (Nat.div_le_self _ _)).trans_le
      (approx_bounds x u Q d.a (divisorInput d.f (i.val+1)) t).1
  · funext i
    rw [vector_read,sent_exact]

def channelCap (S Q : ℕ) := principal (8*((S.size+1)*(2*Q)))

theorem channel_card (h : 0 < d.p) (S Q B : ℕ) :
    (channelOptions S Q B d).card ≤ channelCap S Q :=
  card_image_le.trans (bag_to_principal h)

end
end GraphCounts.BitLayer.OnePass.Cut
