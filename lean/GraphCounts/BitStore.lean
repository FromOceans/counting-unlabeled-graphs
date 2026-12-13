import GraphCounts.IntegratedWords

/-! A contiguous self-delimiting bit string for the stack. Reading a
register pays for the full payload of every intervening word. -/
namespace GraphCounts.Stack
open Binary Arithmetic

def storeBits : Store → Word
  | [] => []
  | x::s => payload x ++ storeBits s

theorem store_cons (x : Word) (s : Store) :
    (storeBits (x::s)).length = (1+2*x.length)+(storeBits s).length := by
  rw [storeBits,List.length_append,payload_length]

def seek : List Unit → Word → Word × ℕ
  | [],s =>
    let x := (parse s).1
    (x,1+2*x.length)
  | _::l,s =>
    let x := parse s
    let z := seek l x.2
    (z.1,(1+2*x.1.length)+z.2)

theorem seek_spec (l : List Unit) (s : Store) :
    (seek l (storeBits s)).1 = fetch l s ∧
    (seek l (storeBits s)).2 ≤ (storeBits s).length+l.length+1 := by
  induction l generalizing s with
  | nil =>
    cases s with
    | nil => exact ⟨rfl,le_rfl⟩
    | cons x s =>
      simp only [seek,storeBits,parse_payload,fetch,List.length_append,payload_length,
        List.length_nil]
      exact ⟨trivial,by omega⟩
  | cons a l ih =>
    cases s with
    | nil =>
      have h := ih []
      simp only [seek,storeBits,parse,fetch,List.length_cons,List.length_nil] at h ⊢
      exact ⟨h.1,by omega⟩
    | cons x s =>
      simp only [seek,storeBits,parse_payload,fetch,List.length_append,payload_length,
        List.length_cons]
      have h := ih s
      exact ⟨h.1,by omega⟩

def load : Arg → Word → Word × ℕ
  | .back l,s => seek l s
  | .imm w,_ => (w,w.length)

theorem load_spec (a : Arg) (s : Store) :
    (load a (storeBits s)).1 = a.read s ∧
    (load a (storeBits s)).2 ≤ (storeBits s).length + a.space := by
  cases a with
  | imm w =>
    simp only [load,Arg.read,Arg.space]
    exact ⟨trivial,by omega⟩
  | back l =>
    obtain ⟨e,b⟩ := seek_spec l s
    exact ⟨e,b.trans (by rw [Arg.space]; omega)⟩

theorem growth (o : Op) (x y : Word) (s : Store) :
    (storeBits (Binary.run o x y::s)).length ≤
      2*Binary.work o x y+(storeBits s).length := by
  rw [store_cons,Binary.run,Binary.work]
  have h := trim_le (raw o x y)
  omega

end GraphCounts.Stack
