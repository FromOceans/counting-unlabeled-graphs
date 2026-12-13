import GraphCounts.FamilyEvents

/-! Polynomial total word volume and binary traversal counts for the
numerical event log. This does not charge the generation of the schedule. -/
namespace GraphCounts.Binary
open Arithmetic

def volume (e : Event) := 1 + e.x.size + e.y.size + e.out.size

theorem volume_le (e : Event) : volume e ≤ 3*e.cost := by
  have h := trim_le (raw e.op e.x.bits e.y.bits)
  change (run e.op e.x.bits e.y.bits).length ≤ _ at h
  rw [event_out,Nat.size_eq_bits_len] at h
  have b := raw_len e.op e.x.bits e.y.bits
  rw [width,Nat.size_eq_bits_len,Nat.size_eq_bits_len] at b
  have t : 1 + e.x.size + e.y.size ≤ (1 + e.x.size + e.y.size)^2 := by nlinarith
  unfold volume Event.cost
  omega

def traffic (l : List Event) := (l.map volume).sum

theorem traffic_le (l : List Event) : traffic l ≤ 3*cost l := by
  induction l with
  | nil => simp [traffic,cost]
  | cons e l ih =>
    simp only [traffic,cost,List.map_cons,List.sum_cons,Nat.mul_add]
    exact Nat.add_le_add (volume_le e) ih

theorem count_le (l : List Event) : l.length ≤ traffic l := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons e l ih =>
    simp only [traffic,List.map_cons,List.sum_cons,List.length_cons,volume] at *
    omega

end GraphCounts.Binary

namespace GraphCounts.UnaryVerifier
open Arithmetic Mark.Joint Decode.Row
variable {A Q : Type} [Fintype A] [Fintype Q] (V : UnaryVerifier A Q)

noncomputable def targetEvents (n : ℕ) (v : Fin (V.queries n) → ℕ) :=
  gatherEvents Finset.univ fun b : V.Targets n =>
    familyEvents (lookup v) (sizes b.val) (target b.val) (V.factor n)

theorem target_account (n : ℕ) (v : Fin (V.queries n) → ℕ) :
    account (V.targetEvents n v) = V.sumRun n v :=
  gather_account fun _ => family_account _ _ _ _

noncomputable def events (n : ℕ) (v : Fin (V.queries n) → ℕ) : Scalar :=
  let y := V.targetEvents n v
  let z := finish (V.steps n+1) y.val
  ⟨z.val,y.log ++ z.log⟩

theorem events_account (n : ℕ) (v : Fin (V.queries n) → ℕ) :
    account (V.events n v) = V.numerical n v := by
  simp only [events,numerical,← target_account,account,Scalar.cost_append]

theorem event_profile :
    ∃ P, NatPolynomial P ∧ ∀ n (v : Fin (V.queries n) → ℕ), (∀ i, v i = a i.val) →
      let z := V.events n v
      z.val = V.witnesses n ∧
      (∀ e ∈ z.log, Binary.run e.op e.x.bits e.y.bits = e.out.bits) ∧
      Binary.traffic z.log + (z.log.map Binary.eventWork).sum ≤ P n := by
  obtain ⟨P,hP,_,u⟩ := V.numerical_profile
  refine ⟨_,(NatPolynomial.const 13).mul hP,?_⟩
  intro n v hv z
  obtain ⟨hv₁,hv₂⟩ := u n v hv
  rw [← V.events_account] at hv₁ hv₂
  refine ⟨hv₁,fun e _ => Binary.event_out e,?_⟩
  change cost z.log ≤ P n at hv₂
  have := Binary.traffic_le z.log
  have := Binary.trace_le z.log
  omega

end GraphCounts.UnaryVerifier
