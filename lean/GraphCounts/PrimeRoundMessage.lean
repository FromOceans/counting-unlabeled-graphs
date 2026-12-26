import GraphCounts.PrimeRoundChannel

/-! A mass tag is shared across all ancestor channels. For fixed
precision the alphabet is independent of the graph order. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


abbrev Packet (S : ℕ) := ℕ × List (Point S)

def packet (S u Q : ℕ) (D : List Channel) (x : ℕ → ℕ) (t : SplitTree) : Packet S :=
  (nodeMass x u t,D.map (sent S u Q x t))

def tupleOptions (S Q B : ℕ) : List Channel → Finset (List (Point S))
  | [] => {[]}
  | d::D => (channelOptions S Q B d ×ˢ tupleOptions S Q B D).image
      fun z => z.1 :: z.2

def packetOptions (S u Q : ℕ) (D : List Channel) : Finset (Packet S) :=
  (range (4*S+1)).biUnion fun j =>
    (tupleOptions S Q (j*u) D).image fun L => (j*u,L)

def packetCap (S Q H : ℕ) := (4*S+1) * channelCap S Q ^ H

variable {S n u Q H : ℕ} {D : List Channel} {t : SplitTree} {x : ℕ → ℕ}

theorem tuple_card (h : ∀ d ∈ D, 0 < d.p) (S Q B : ℕ) :
    (tupleOptions S Q B D).card ≤ channelCap S Q ^ D.length := by
  induction D with
  | nil => simp [tupleOptions]
  | cons d D ih =>
    obtain ⟨v,a⟩ := List.forall_mem_cons.mp h
    rw [tupleOptions,List.length_cons,pow_succ']
    apply card_image_le.trans
    rw [card_product]
    exact Nat.mul_le_mul (channel_card v _ _ _) (ih a)

theorem packet_card (h : ∀ d ∈ D, 0 < d.p) (r : D.length ≤ H) (S u Q : ℕ) :
    (packetOptions S u Q D).card ≤ packetCap S Q H := by
  apply card_biUnion_le.trans
  have v : 0 < channelCap S Q := principal_pos _
  apply le_trans (b := ∑ _j ∈ range (4*S+1), channelCap S Q ^ H)
  · exact sum_le_sum fun j _ => card_image_le.trans
      ((tuple_card h S Q (j*u)).trans (Nat.pow_le_pow_right v r))
  · simp [packetCap]

theorem tuple_mem (h : ∀ d ∈ D, d.ok S t) (v : 0 < u) (y : 0 < Q) (x : ℕ → ℕ) :
    D.map (sent S u Q x t) ∈ tupleOptions S Q (nodeMass x u t) D := by
  induction D with
  | nil => simp [tupleOptions]
  | cons d D ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp h
    rw [tupleOptions]
    exact mem_image.mpr ⟨(_, _),mem_product.mpr ⟨sent_mem a v y x,ih b⟩,rfl⟩

theorem mass_index (v : 0 < S) (b : nodeMass x (massUnit n S) t ≤ 2*n) :
    ∃ j ∈ range (4*S+1), j * massUnit n S = nodeMass x (massUnit n S) t := by
  let u := massUnit n S
  have f : 0 < u := by unfold u massUnit; omega
  have k := Nat.lt_mul_div_succ n v
  have a : n/S+1 ≤ 2*u := by unfold u massUnit; omega
  have w : n ≤ S*(2*u) := k.le.trans (Nat.mul_le_mul_left _ a)
  refine ⟨nodeMass x u t / u,mem_range.mpr (Nat.lt_succ_of_le ?_),?_⟩
  · exact Nat.div_le_of_le_mul (by nlinarith only [w,b])
  · rw [mul_comm]
    exact Nat.mul_div_cancel' (node_bounds x f t).2.2

theorem packet_mem (h : ∀ d ∈ D, d.ok S t) (v : 0 < S) (y : 0 < Q)
    (b : nodeMass x (massUnit n S) t ≤ 2*n) :
    packet S (massUnit n S) Q D x t ∈ packetOptions S (massUnit n S) Q D := by
  obtain ⟨j,m,e⟩ := mass_index v b
  have a : 0 < massUnit n S := by unfold massUnit; omega
  apply mem_biUnion.mpr
  refine ⟨j,m,mem_image.mpr ⟨D.map (sent S (massUnit n S) Q x t),?_,?_⟩⟩
  · rw [e]; exact tuple_mem h a y x
  · rw [e]; rfl

end
end GraphCounts.BitLayer.OnePass.Cut
