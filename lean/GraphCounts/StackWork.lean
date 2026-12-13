import GraphCounts.StackCode

/-! Space for the program and list traversals during evaluation. An argument
uses a tag and a terminated payload, with two bits per payload symbol.
Reading also pays for copying the returned word. -/
namespace GraphCounts.Stack
open Arithmetic Binary Register

def Arg.space : Arg → ℕ
  | .imm w => 2 + 2*w.length
  | .back ds => 2 + 2*ds.length

def Arg.access (a : Arg) (s : Store) := a.space + (a.read s).length

def Program.space : Program → ℕ
  | .stop a => 4 + a.space
  | .push _ a b t => 4 + a.space + b.space + t.space

def toll (op : Op) (a b : Arg) (s : Store) :=
  4 + a.access s + b.access s + Binary.work op (a.read s) (b.read s)

def Program.work : Program → Store → ℕ
  | .stop a,s => 4 + a.access s
  | .push op a b t,s =>
    toll op a b s + t.work (Binary.run op (a.read s) (b.read s) :: s)

theorem space_le (p : Program) (s : Store) : p.space ≤ p.work s := by
  induction p generalizing s with
  | stop a => simp [Program.space,Program.work,Arg.access]
  | push op a b t ih =>
    rw [Program.space,Program.work]
    apply Nat.add_le_add _ (ih _)
    unfold toll Arg.access
    omega

variable {ι κ : Type} {idx : ι → ℕ} {v : ι → ℕ} {s : Store} {M : ℕ}

theorem Agrees.access (h : Agrees idx v s) (a : Src ι) (hs : s.length ≤ M) :
    (address idx a).access s ≤ 2 + 2*M + 3*(a.read v).size := by
  rw [Arg.access,h.arg,Nat.size_eq_bits_len]
  cases a with
  | lit n =>
    simp only [address,Arg.space,Src.read,Nat.size_eq_bits_len]
    omega
  | slot i =>
    have := h.bound i
    simp only [address,Arg.space,List.length_replicate]
    omega

theorem toll_le (op : Op) (a b : Src ι) (h : Agrees idx v s) (hs : s.length ≤ M) :
    toll op (address idx a) (address idx b) s ≤
      (4*M+21)*(Event.mk op (a.read v) (b.read v)).cost := by
  let e : Event := ⟨op,a.read v,b.read v⟩
  have e1 : 1 + (a.read v).size + (b.read v).size ≤ e.cost := by
    change 1 + e.x.size + e.y.size ≤ (1 + e.x.size + e.y.size)^2
    nlinarith
  have hm := Nat.mul_le_mul_left (4*M) (show 1 ≤ e.cost by omega)
  have ha := h.access a hs
  have hb := h.access b hs
  have he : Binary.work op (a.read v).bits (b.read v).bits ≤ 10*e.cost := event_le e
  rw [toll,h.arg,h.arg]
  change _ ≤ (4*M+21)*e.cost
  rw [Nat.add_mul]
  omega

theorem lower_work (o : κ) (p : Code ι κ) (h : Agrees idx v s)
    (hs : s.length + p.gates ≤ M) :
    (lower idx o p).work s ≤
      (4*M+21)*p.costAt v + (6+2*M+3*((p.run v).1 o).size) := by
  induction p generalizing s with
  | ret w =>
    have a := h.access (w o) ((Nat.le_add_right _ _).trans hs)
    rw [lower,Program.work]
    change _ ≤ (4*M+21)*0 + (6+2*M+3*((w o).read v).size)
    omega
  | gate op a b t ih =>
    let e : Event := ⟨op,a.read v,b.read v⟩
    have hs' : (e.out.bits::s).length + t.gates ≤ M := by
      rw [Code.gates] at hs
      rw [List.length_cons]
      omega
    have g := ih o (h.push e.out) hs'
    have z := toll_le op a b h ((Nat.le_add_right _ _).trans hs)
    rw [lower,Program.work,h.arg,h.arg,
      show Binary.run op (a.read v).bits (b.read v).bits = e.out.bits from event_out e]
    apply (Nat.add_le_add z g).trans
    simp only [Code.costAt,Code.run,cost,List.map_cons,List.sum_cons,Nat.mul_add,add_assoc,e]
    exact le_rfl

end GraphCounts.Stack
