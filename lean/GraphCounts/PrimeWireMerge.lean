import GraphCounts.PrimeWireGate
import GraphCounts.MergeCount

/-! Each join consumes the first vector for its own cross term.
All later vectors are forwarded with one more rounding step. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset Decode
open scoped Classical
noncomputable section


variable {S u Q n w : ℕ} {D : List Channel} {l r : SplitTree} {g p : ℕ}

def addTuples (Q B : ℕ) : List Channel → List (Point S) → List (Point S) → List (Point S)
  | d::D, a::A, b::C =>
    (fun i => downStep Q d.a B (a i + b i)) :: addTuples Q B D A C
  | _,_,_ => []

def forward (Q : ℕ) (D : List Channel) (A B : Packet S) : Packet S :=
  (A.1 + B.1,addTuples Q (A.1+B.1) D A.2.tail B.2.tail)

def localCost (g : ℕ) (A B : Packet S) :=
  bilinearCost g (A.2.headD 0) (B.2.headD 0)

theorem packet_join (S u Q g p : ℕ) (D : List Channel) (x : ℕ → ℕ) (l r : SplitTree) :
    forward Q D (packet S u Q (highChannel g p :: D) x l)
      (packet S u Q (lowChannel g p :: D) x r) = packet S u Q D x (.fork g p l r) := by
  have k : addTuples Q (nodeMass x u l+nodeMass x u r) D
      (D.map (sent S u Q x l)) (D.map (sent S u Q x r)) =
      D.map (sent S u Q x (.fork g p l r)) := by
    induction D with
    | nil => rfl
    | cons d D ih =>
      rw [List.map_cons,List.map_cons,List.map_cons,addTuples,ih]
      rfl
  exact Prod.ext rfl k

theorem packet_cross (S u Q g p : ℕ) (D : List Channel) (x : ℕ → ℕ) (l r : SplitTree) :
    localCost g (packet S u Q (highChannel g p :: D) x l)
      (packet S u Q (lowChannel g p :: D) x r) = approxCross S u Q g p x l r := rfl

def amplitude (S u Q : ℕ) (x : ℕ → ℕ) (t : SplitTree) : ℚ :=
  2 ^ approxEnergy S u Q x t / (z (expandAt x t) : ℚ)

theorem amplitude_join (S u Q g p : ℕ) (x : ℕ → ℕ)
    (nd : (labels l ++ labels r).Nodup) :
    amplitude S u Q x l * amplitude S u Q x r * 2^approxCross S u Q g p x l r =
      amplitude S u Q x (.fork g p l r) := by
  have d : ∀ i ∈ expandAt x l, i ∉ expandAt x r := by
    intro i a b
    exact (List.nodup_append.mp nd).2.2 i (expand_support x l i a) i (expand_support x r i b) rfl
  simp only [amplitude,approxEnergy,expandAt,z_append d,Nat.cast_mul,pow_add]
  rw [div_mul_div_comm,div_mul_eq_mul_div]

def mergeGate (Q g : ℕ) (D : List Channel) (enc : Packet S → Fin w)
    (L R : Fin w → Packet S) :=
  route fun i j => signal (enc (forward Q D (L i) (R j))) (2^localCost g (L i) (R j))

theorem merge_ok (enc : Packet S → Fin w) (L R : Fin w → Packet S)
    (x : ℕ → ℕ) {i j : Fin w} (nd : (labels l ++ labels r).Nodup)
    (a : L i = packet S u Q (highChannel g p :: D) x l)
    (b : R j = packet S u Q (lowChannel g p :: D) x r) :
    mergeGate Q g D enc L R (signal i (amplitude S u Q x l))
        (signal j (amplitude S u Q x r)) =
      signal (enc (packet S u Q D x (.fork g p l r))) (amplitude S u Q x (.fork g p l r)) := by
  rw [mergeGate,route_signal,scale_signal,a,b,packet_join,packet_cross,amplitude_join _ _ _ _ _ _ nd]

end
end GraphCounts.BitLayer.OnePass.Cut
