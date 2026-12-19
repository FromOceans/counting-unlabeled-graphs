import GraphCounts.PrefixStep
import GraphCounts.TapePostprocess

/-! A polynomial-time answer stream from a polynomial-time individual
answer routine. The loop runs backwards to put index zero at the top. -/
namespace GraphCounts.While
open Multi Binary Stack Mark.Joint

namespace Prefix

def packed (f : ℕ → Word) (n : ℕ) := storeBits (List.ofFn fun i : Fin n => f i)

theorem store_concat (s : Store) (x : Word) :
    storeBits (s.concat x) = storeBits s ++ payload x := by
  induction s with
  | nil => simp [storeBits]
  | cons y s ih => simp only [List.concat_cons,storeBits,ih,List.append_assoc]

theorem packed_succ (f : ℕ → Word) (n : ℕ) :
    packed f (n+1) = packed f n ++ payload (f n) := by
  rw [packed,List.ofFn_succ',store_concat]
  rfl

variable {I : Type} [Fintype I]

def live : Test (Ports I) Bool := fun w => (w (.inl (.inl false))).isSome

def loop (p : Code I Bool) (src : I → Option Bool) (o : I) : Prefix.Program I :=
  .loop live (body p src o)

theorem loop_exec {p : Code I Bool} {src : I → Option Bool} {o : I}
    {f : ℕ → Word} {T : ℕ → ℕ} (h : Realizes p src o f T) (hT : NatPolynomial T)
    (n r : ℕ) (e : n ≤ r) (s : Word) :
    Within (loop p src o) (state I n [] s) (state I 0 [] (packed f n ++ s))
      (n*(10*r+7*T r+13)+1) := by
  induction n generalizing s with
  | zero =>
    rw [zero_mul]
    exact (Exec.stop (by rfl)).within
  | succ n ih =>
    have le : n ≤ r := by omega
    have b := Decode.Row.poly_mono hT le
    rw [packed_succ,List.append_assoc,Nat.succ_mul]
    exact (Within.more (b := live) (by rfl) (body_exec h n s)
      (ih le (payload (f n) ++ s))).weaken (by omega)

def source (I : Type) : Ports I → Option Bool
  | .inl (.inl false) => some true
  | _ => none

omit [Fintype I] in
theorem initial (I : Type) (n : ℕ) : unaryData (source I) n = state I n [] [] := by
  funext i; rcases i with ((b|i)|i)
  · cases b <;> rfl
  · rfl
  · cases i <;> rfl

end Prefix

theorem StackPoly.prefix {f : ℕ → Word} (h : StackPoly f) : StackPoly (Prefix.packed f) := by
  obtain ⟨I,_,p,src,o,T,hT,e⟩ := h
  have c := (((NatPolynomial.const 10).mul .var).add ((NatPolynomial.const 7).mul hT)).add
    (.const 13)
  refine ⟨_,inferInstance,Prefix.loop p src o,Prefix.source I,.inr .mem,_,
    (NatPolynomial.var.mul c).add (.const 1),?_⟩
  intro n
  rw [Prefix.initial]
  obtain ⟨k,a,b⟩ := Prefix.loop_exec e hT n n le_rfl []
  rw [List.append_nil] at a
  exact ⟨_,_,a,b,rfl⟩

theorem StackPoly.graph_prefix (h : StackPoly (fun i => (a i).bits)) : StackPoly graphBits :=
  h.prefix

end GraphCounts.While
