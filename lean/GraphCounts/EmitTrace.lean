import GraphCounts.FlatProfile

/-! Forward bit traces of the existing permanent-register compiler.
A trace theorem is stable under an arbitrary earlier instruction list. -/
namespace GraphCounts.Flat
open Binary Register Arithmetic Stack
variable {ι κ σ : Type}

def instruction (d : ℕ) (o : Op) (x y : Ref) :=
  (true::tag o) ++ ((arg d x).pack ++ (arg d y).pack)

def bytes : List Line → ℕ → Word
  | [],_ => []
  | a::l,d => bytes l (d-1) ++ instruction (d-1) a.op a.x a.y

theorem rewind_pack (l : List Line) (d : ℕ) (p : Program) :
    (rewind l d p).pack = bytes l d ++ p.pack := by
  induction l generalizing d p with
  | nil => rfl
  | cons a l ih =>
    rw [rewind,ih,bytes]
    simp only [instruction,Program.pack,List.cons_append,List.append_assoc]

def Emits (p : Code ι κ) (d : ℕ) (v : ι → Ref) (w : Word) (k : ℕ) (u : κ → Ref) : Prop :=
  ∀ l : List Line, ∃ t : List Line, flatten p ⟨d,l⟩ v = (⟨k,t⟩,u) ∧
    bytes t k = bytes l d ++ w

namespace Emits
variable {p : Code ι κ} {d k m : ℕ} {v : ι → Ref} {w z : Word} {u : κ → Ref}

theorem count_eq (a : Emits p d v w k u) : k = d+p.gates := by
  obtain ⟨_,h,_⟩ := a []
  have e := count p ⟨d,[]⟩ v
  rw [h] at e
  exact e

theorem ret (f : κ → Src ι) (d : ℕ) (v : ι → Ref) :
    Emits (.ret f) d v [] d (mapSrc v f) := fun l => ⟨l,rfl,(List.append_nil _).symm⟩

theorem seq {q : Code κ σ} {t : σ → Ref}
    (a : Emits p d v w k u) (b : Emits q k u z m t) :
    Emits (p.seq q) d v (w ++ z) m t := by
  intro l
  obtain ⟨l₁,h,e⟩ := a l
  obtain ⟨l₂,g,f⟩ := b l₁
  exact ⟨l₂,by rw [chain,h]; exact g,by rw [f,e,List.append_assoc]⟩

theorem pair {q : Code ι σ} {t : σ → Ref}
    (a : Emits p d v w k u) (b : Emits q k v z m t) :
    Emits (p.pair q) d v (w ++ z) m (Sum.elim u t) := by
  intro l
  obtain ⟨l₁,h,e⟩ := a l
  obtain ⟨l₂,g,f⟩ := b l₁
  exact ⟨l₂,by simp only [Flat.pair,h,g],by rw [f,e,List.append_assoc]⟩

theorem keep (a : Emits p d v w k u) :
    Emits p.keep d v w k (Sum.elim v u) := by
  intro l
  obtain ⟨t,h,e⟩ := a l
  exact ⟨t,by simp only [Flat.keep,h],e⟩

theorem post (a : Emits p d v w k u) (f : σ → Src κ) :
    Emits (p.post f) d v w k (mapSrc u f) := by
  intro l
  obtain ⟨t,h,e⟩ := a l
  exact ⟨t,by simp only [Flat.post,h],e⟩

theorem rewire (f : ι → Src σ) (s : σ → Ref) (a : Emits p d (mapSrc s f) w k u) :
    Emits (p.rewire f) d s w k u := by
  intro l
  rw [route]
  exact a l

theorem bin {p q : Code ι Unit} {x y : Unit → Ref}
    (a : Emits p d v w k x) (b : Emits q k v z m y) (o : Op) :
    Emits (Code.binary o p q) d v (w ++ z ++ instruction m o (x ()) (y ())) (m+1)
      (fun _ => .result m) := by
  intro l
  obtain ⟨l₁,h,e⟩ := a l
  obtain ⟨l₂,g,f⟩ := b l₁
  refine ⟨⟨o,x (),y ()⟩::l₂,by simp only [binary,h,g,push],?_⟩
  simp only [bytes,Nat.add_sub_cancel,f,e,List.append_assoc]

theorem lower_pack (idx : ι → ℕ) (o : κ)
    (h : Emits p 0 (fun i => .original (idx i)) w k u) :
    (Stack.lower idx o p).pack = w ++ (Program.stop (arg k (u o))).pack := by
  obtain ⟨t,e,b⟩ := h []
  have q := finish_eq p empty (v := fun i => .original (idx i)) (idx := idx)
    (fun i => Position.original (idx i)) o
  unfold empty at q
  rw [e] at q
  change finish ⟨k,t⟩ (u o) = Stack.lower idx o p at q
  rw [← q,finish,rewind_pack]
  simp only [b,bytes,List.nil_append]

end Emits
end GraphCounts.Flat
