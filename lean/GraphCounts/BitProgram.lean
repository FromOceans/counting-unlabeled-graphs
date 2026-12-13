import GraphCounts.StackWork

/-! A binary format and a streaming interpreter. A four-bit header
distinguishes return and the five operations. Each argument has a tag
followed by a self-delimiting payload. -/
namespace GraphCounts.Stack
open Arithmetic Binary

def payload : Word → Word
  | [] => [false]
  | b::bs => true::b::payload bs

def parse : Word → Word × Word
  | true::b::bs =>
    let t := parse bs
    (b::t.1,t.2)
  | false::bs => ([],bs)
  | _ => ([],[])

theorem parse_payload (w s : Word) : parse (payload w ++ s) = (w,s) := by
  induction w with
  | nil => rfl
  | cons b bs ih => simp only [payload,List.cons_append,parse,ih]

theorem payload_length (w : Word) : (payload w).length = 1+2*w.length := by
  induction w with
  | nil => rfl
  | cons b bs ih => rw [payload,List.length_cons,List.length_cons,ih,List.length_cons]; omega

def Arg.pack : Arg → Word
  | .imm w => false::payload w
  | .back ds => true::payload (ds.map (fun _ => false))

def argument : Word → Arg × Word
  | [] => (.imm [],[])
  | b::bs =>
    let t := parse bs
    (if b then .back (t.1.map fun _ => ()) else .imm t.1,t.2)

theorem unpack (a : Arg) (s : Word) : argument (a.pack ++ s) = (a,s) := by
  cases a with
  | imm w => simp [Arg.pack,argument,parse_payload]
  | back ds =>
    simp only [Arg.pack,List.cons_append,argument,parse_payload,if_true,List.map_map]
    have h : (fun _ : Bool => ()) ∘ (fun _ : Unit => false) = id := by funext x; cases x; rfl
    rw [h,List.map_id]

theorem pack_length (a : Arg) : a.pack.length = a.space := by
  cases a <;> simp only [Arg.pack,List.length_cons,payload_length,Arg.space,List.length_map] <;> omega

def tag : Op → Word
  | .add => [false,false,false]
  | .sub => [false,false,true]
  | .mul => [false,true,false]
  | .div => [false,true,true]
  | .mod => [true,false,false]

def decodeTag : Bool → Bool → Bool → Op
  | false,false,false => .add
  | false,false,true => .sub
  | false,true,false => .mul
  | false,true,true => .div
  | true,_,_ => .mod

def Program.pack : Program → Word
  | .stop a => false::false::false::false::a.pack
  | .push op a b t => true::(tag op ++ (a.pack ++ (b.pack ++ t.pack)))

theorem program_length (p : Program) : p.pack.length = p.space := by
  induction p with
  | stop a => simp only [Program.pack,List.length_cons,pack_length,Program.space]; omega
  | push op a b t ih =>
    have h : (tag op).length = 3 := by cases op <;> rfl
    simp only [Program.pack,List.length_cons,List.length_append,h,ih,pack_length,Program.space]
    omega

def interpret : ℕ → Word → Store → Word
  | 0,_,_ => []
  | _+1,false::_::_::_::bs,s => (argument bs).1.read s
  | n+1,true::x::y::z::bs,s =>
    let a := argument bs
    let b := argument a.2
    let w := Binary.run (decodeTag x y z) (a.1.read s) (b.1.read s)
    interpret n b.2 (w::s)
  | _+1,_,_ => []

theorem interpret_pack (p : Program) (s : Store) (n : ℕ) (hn : p.space ≤ n) :
    interpret n p.pack s = p.eval s := by
  induction p generalizing n s with
  | stop a =>
    cases n with
    | zero => rw [Program.space] at hn; omega
    | succ n =>
      rw [Program.pack,interpret,Program.eval]
      have h := unpack a []
      rw [List.append_nil] at h
      rw [h]
  | push op a b t ih =>
    rw [Program.space] at hn
    cases n with
    | zero => omega
    | succ n =>
      have ht := ih (Binary.run op (a.read s) (b.read s)::s) n (by omega)
      cases op <;> simp only [Program.pack,tag,List.cons_append,List.nil_append,interpret,
        unpack,decodeTag,Program.eval] <;> exact ht

def execute (w : Word) (s : Store) := interpret w.length w s

theorem execute_eq (p : Program) (s : Store) : execute p.pack s = p.eval s :=
  interpret_pack p s _ (program_length p).ge

end GraphCounts.Stack
