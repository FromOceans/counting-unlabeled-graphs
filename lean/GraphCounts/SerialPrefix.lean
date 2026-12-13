import GraphCounts.SerialStack

/-! Write each answer directly into the packed store. The number of
written bits is at most twice the original prefix charge. -/
namespace GraphCounts
open Binary Stack
variable {k : ℕ}

def writeAnswers (g : WordOracle) : List (Fin k) → Word × ℕ
  | [] => ([],0)
  | i::l =>
    let a := g i
    let b := writeAnswers g l
    let z := Flat.payloadInto id a.1 b.1
    (z.1,i.val+1+a.2+z.2+b.2)

def answerList (g : WordOracle) (l : List (Fin k)) :=
  l.map fun i : Fin k =>
    let z := g i
    (z.1,i.val+1+z.2+z.1.length)

theorem writeAnswers_spec (g : WordOracle) (l : List (Fin k)) :
    let a := answerList g l
    let s := storeBits (a.map Prod.fst)
    let t := (a.map Prod.snd).sum
    (writeAnswers g l).1 = s ∧ s.length ≤ 2*t ∧ (writeAnswers g l).2 ≤ 2*t := by
  induction l with
  | nil => exact ⟨rfl,le_rfl,le_rfl⟩
  | cons i l ih =>
    dsimp only at ih ⊢
    obtain ⟨e,u,v⟩ := ih
    rw [writeAnswers]
    simp only [Flat.payloadInto_eq,List.map_id,e,answerList,List.map_cons,List.sum_cons,
      storeBits,List.length_append,payload_length] at u v ⊢
    exact ⟨trivial,by omega,by omega⟩

def serialPrefix (g : WordOracle) (k : ℕ) := writeAnswers g (List.finRange k)

theorem serialPrefix_spec (g : WordOracle) (k : ℕ) :
    (serialPrefix g k).1 = storeBits (prefixWords g k).1 ∧
    (storeBits (prefixWords g k).1).length ≤ 2*(prefixWords g k).2 ∧
    (serialPrefix g k).2 ≤ 2*(prefixWords g k).2 :=
  writeAnswers_spec g (List.finRange k)

end GraphCounts
