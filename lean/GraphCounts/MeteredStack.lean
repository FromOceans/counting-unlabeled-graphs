import GraphCounts.UnifiedBuilder

/-! Execute a bit string and return the stack charge with its answer.
Only the bit string and the input words are needed at run time. -/
namespace GraphCounts.Stack
open Binary

def metered : ℕ → Word → Store → Word × ℕ
  | 0,_,_ => ([],0)
  | _+1,false::_::_::_::bs,s =>
    let a := (argument bs).1
    let x := a.read s
    (x,4+(a.space+x.length))
  | n+1,true::x::y::z::bs,s =>
    let a := argument bs
    let b := argument a.2
    let u := a.1.read s
    let v := b.1.read s
    let o := decodeTag x y z
    let t := metered n b.2 (Binary.run o u v::s)
    (t.1,4+(a.1.space+u.length)+(b.1.space+v.length)+Binary.work o u v+t.2)
  | _+1,_,_ => ([],0)

theorem metered_pack (p : Program) (s : Store) (n : ℕ) (hn : p.space ≤ n) :
    metered n p.pack s = (p.eval s,p.work s) := by
  induction p generalizing n s with
  | stop a =>
    cases n with
    | zero => rw [Program.space] at hn; omega
    | succ n =>
      have h := unpack a []
      rw [List.append_nil] at h
      rw [Program.pack,metered,h]
      rfl
  | push op a b p ih =>
    rw [Program.space] at hn
    cases n with
    | zero => omega
    | succ n =>
      have t := ih (Binary.run op (a.read s) (b.read s)::s) n (by omega)
      cases op <;> simp only [Program.pack,tag,List.cons_append,List.nil_append,metered,
        unpack,decodeTag,t,Program.eval,Program.work,toll,Arg.access]

def evaluate (w : Word) (s : Store) :=
  let n := w.length
  let z := metered n w s
  (z.1,n+z.2)

theorem evaluate_pack (p : Program) (s : Store) :
    evaluate p.pack s = (execute p.pack s,p.pack.length+p.work s) := by
  rw [evaluate,metered_pack p s _ (program_length p).ge,execute_eq]

end GraphCounts.Stack
