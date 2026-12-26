import GraphCounts.PrimeWireMerge

/-! Compile the retained hierarchy into a read-once rational
contraction. The induction only requires a local bound on rounded mass. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


variable {S Q H n w : ℕ} {D : List Channel} {t : SplitTree}

theorem packet_pos (S Q H : ℕ) : 0 < packetCap S Q H := by
  have : 0 < channelCap S Q := principal_pos _
  unfold packetCap
  positivity

def tipSignal (S u Q : ℕ) (D : List Channel) (enc : Packet S → Fin w)
    (i k : ℕ) : Wire w :=
  signal (enc (packet S u Q D (fun _ => k) (.tip i)))
    (amplitude S u Q (fun _ => k) (.tip i))

theorem tip_signal (S u Q : ℕ) (D : List Channel) (enc : Packet S → Fin w)
    (i : ℕ) (x : ℕ → ℕ) :
    tipSignal S u Q D enc i (x i) =
      signal (enc (packet S u Q D x (.tip i))) (amplitude S u Q x (.tip i)) := by
  have h : sent S u Q (fun _ => x i) (.tip i) = sent S u Q x (.tip i) := by
    funext d j
    rfl
  simp only [tipSignal,packet,h]
  rfl

theorem compile_tree (n : ℕ) (v : 0 < S) (y : 0 < Q)
    (a : Admissible S t) (nd : (labels t).Nodup)
    (h : ∀ d ∈ D, d.ok S t) (k : D.length + levels t ≤ H+1) :
    ∃ T : Contraction (packetCap S Q H), ∃ dec : Fin (packetCap S Q H) → Packet S,
      leaves T = labels t ∧ ∀ x : ℕ → ℕ, nodeMass x (massUnit n S) t ≤ 2*n →
        ∃ i, dec i = packet S (massUnit n S) Q D x t ∧
          contract T x = signal i (amplitude S (massUnit n S) Q x t) := by
  induction t generalizing D with
  | tip i =>
    rw [levels] at k
    obtain ⟨e,f,b⟩ := alphabet_code _ (packet_pos S Q H) (packet_card
      (fun d m => (h d m).1) (by omega : D.length ≤ H) S (massUnit n S) Q)
    refine ⟨.input i (tipSignal S (massUnit n S) Q D e i),f,rfl,?_⟩
    intro x hx
    exact ⟨_,b _ (packet_mem h v y hx),tip_signal _ _ _ _ e i x⟩
  | fork g p l r il ir =>
    rw [levels] at k
    obtain ⟨e,f,b⟩ := alphabet_code _ (packet_pos S Q H) (packet_card
      (fun d m => (h d m).1) (by omega : D.length ≤ H) S (massUnit n S) Q)
    obtain ⟨vg,vp,hi,lo,al,ar⟩ := a
    have hl : ∀ d ∈ highChannel g p :: D, d.ok S l := by
      rw [List.forall_mem_cons]
      constructor
      · exact ⟨vp,by simpa [highChannel] using Nat.le_mul_of_pos_left p vg,
          fun i w => high_fit vp (hi i w)⟩
      · intro d m
        obtain ⟨c,j,q⟩ := h d m
        exact ⟨c,j,fun i w => q i (List.mem_append.mpr (.inl w))⟩
    have hr : ∀ d ∈ lowChannel g p :: D, d.ok S r := by
      rw [List.forall_mem_cons]
      constructor
      · exact ⟨vp,Nat.le_mul_of_pos_right p vg,fun i w => low_fit (lo i w)⟩
      · intro d m
        obtain ⟨c,j,q⟩ := h d m
        exact ⟨c,j,fun i w => q i (List.mem_append.mpr (.inr w))⟩
    rw [labels] at nd
    obtain ⟨L,dL,uL,tL⟩ := il al (List.nodup_append.mp nd).1 hl
      (by rw [List.length_cons]; omega)
    obtain ⟨R,dR,uR,tR⟩ := ir ar (List.nodup_append.mp nd).2.1 hr
      (by rw [List.length_cons]; omega)
    refine ⟨.join L R (mergeGate Q g D e dL dR),f,by rw [leaves,labels,uL,uR],?_⟩
    intro x hx
    refine ⟨_,b _ (packet_mem h v y hx),?_⟩
    rw [nodeMass] at hx
    obtain ⟨i,ai,ci⟩ := tL x (by omega)
    obtain ⟨j,aj,cj⟩ := tR x (by omega)
    rw [contract,ci,cj]
    exact merge_ok e dL dR x nd ai aj

end
end GraphCounts.BitLayer.OnePass.Cut
