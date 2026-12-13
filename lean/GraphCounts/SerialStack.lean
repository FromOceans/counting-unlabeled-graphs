import GraphCounts.SerialWork

/-! The interpreter takes two bit strings. It uses no list of word pointers. -/
namespace GraphCounts.Stack
open Binary Arithmetic

def serial : ℕ → Word → Word → Word × ℕ
  | 0,_,_ => ([],0)
  | _+1,false::_::_::_::bs,s =>
    let a := (argument bs).1
    let x := load a s
    (x.1,4+a.space+2*x.2)
  | n+1,true::x::y::z::bs,s =>
    let a := argument bs
    let b := argument a.2
    let u := load a.1 s
    let v := load b.1 s
    let o := decodeTag x y z
    let w := Flat.payloadInto id (Binary.run o u.1 v.1) s
    let t := serial n b.2 w.1
    (t.1,4+a.1.space+b.1.space+2*u.2+2*v.2+Binary.work o u.1 v.1+w.2+t.2)
  | _+1,_,_ => ([],0)

theorem serial_push (o : Op) (a b : Arg) (p : Program) (s : Store) (n : ℕ) :
    serial (n+1) (Program.push o a b p).pack (storeBits s) =
      let t := serial n p.pack (storeBits (Binary.run o (a.read s) (b.read s)::s))
      (t.1,stepFee o a b (storeBits s)+t.2) := by
  have x := (load_spec a s).1
  have y := (load_spec b s).1
  cases o <;> simp only [Program.pack,tag,List.cons_append,List.nil_append,serial,unpack,
    decodeTag,Flat.payloadInto_eq,List.map_id,stepFee,x,y,storeBits]

theorem serial_pack (p : Program) (s : Store) (n : ℕ) (hn : p.space ≤ n) :
    serial n p.pack (storeBits s) = (p.eval s,serialWork p s) := by
  induction p generalizing s n with
  | stop a =>
    cases n with
    | zero => rw [Program.space] at hn; omega
    | succ n =>
      have e := unpack a []
      rw [List.append_nil] at e
      rw [Program.pack,serial,e]
      simp only [(load_spec a s).1,Program.eval,serialWork,stopFee]
  | push o a b p ih =>
    rw [Program.space] at hn
    cases n with
    | zero => omega
    | succ n =>
      rw [serial_push]
      simp only [ih _ n (by omega),Program.eval,serialWork]

def process (w s : Word) :=
  let t := serial w.length w s
  (t.1,w.length+t.2)

theorem process_pack (p : Program) (s : Store) :
    process p.pack (storeBits s) = (execute p.pack s,p.pack.length+serialWork p s) := by
  rw [process,serial_pack p s _ (program_length p).ge,execute_eq]

end GraphCounts.Stack
