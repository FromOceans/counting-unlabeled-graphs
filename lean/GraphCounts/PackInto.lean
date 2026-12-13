import GraphCounts.Rebuild

/-! Serialize without appending variable-length lists. The counter records
one write per output bit, including terminators and instruction headers. -/
namespace GraphCounts.Flat
open Stack Binary

def payloadInto {α : Type} (bit : α → Bool) : List α → Word → Word × ℕ
  | [],s => (false::s,1)
  | x::l,s =>
    let a := payloadInto bit l s
    (true::bit x::a.1,a.2+2)

theorem payloadInto_eq {α : Type} (bit : α → Bool) (l : List α) (s : Word) :
    payloadInto bit l s = (payload (l.map bit) ++ s,1+2*l.length) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [payloadInto,ih,List.map_cons,payload,List.cons_append,List.length_cons,
      Prod.mk.injEq,true_and]
    omega

def argInto : Arg → Word → Word × ℕ
  | .imm w,s =>
    let a := payloadInto id w s
    (false::a.1,a.2+1)
  | .back ds,s =>
    let a := payloadInto (fun _ => false) ds s
    (true::a.1,a.2+1)

theorem argInto_eq (a : Arg) (s : Word) : argInto a s = (a.pack ++ s,a.space) := by
  cases a <;> simp only [argInto,payloadInto_eq,Arg.pack,Arg.space,List.cons_append,
    List.map_id,Prod.mk.injEq,true_and] <;> omega

def serialize : Program → Word × ℕ
  | .stop x =>
    let a := argInto x []
    (false::false::false::false::a.1,4+a.2)
  | .push op x y t =>
    let z := serialize t
    let b := argInto y z.1
    let a := argInto x b.1
    (true::(tag op ++ a.1),4+a.2+b.2+z.2)

theorem serialize_eq (p : Program) : serialize p = (p.pack,p.space) := by
  induction p with
  | stop x => simp only [serialize,argInto_eq,List.append_nil,Program.pack,Program.space]
  | push op x y t ih => simp only [serialize,ih,argInto_eq,Program.pack,Program.space]

end GraphCounts.Flat
