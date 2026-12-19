import GraphCounts.ReadVisit

/-! Prefix of the serialized store traversed by a unary stack offset.
An out-of-range reference costs time but never creates a fake entry. -/
namespace GraphCounts.While.Reader
open Multi Binary Stack

def top (s : Store) := s.headD []

def block : Store → Word
  | [] => []
  | x::_ => payload x

def fee (s : Store) := 1+2*(top s).length

theorem block_append (s : Store) : block s ++ storeBits s.tail = storeBits s := by
  cases s <;> rfl

theorem block_le (s : Store) : (block s).length ≤ fee s := by
  cases s with
  | nil => exact Nat.zero_le _
  | cons x s => exact (payload_length x).le

theorem visit_store (k : Bool) (p : Word) (s : Store) (r : Word) :
    Exec (visit k) (env p (storeBits s) [] r [])
      (env p (storeBits s.tail) (if k then (top s).reverse else [])
        ((block s).reverse ++ r) []) (2*fee s+1) := by
  cases s with
  | nil => cases k <;> exact visit_empty _ _ _ _
  | cons x s =>
    have h := visit_exec k p x (storeBits s) [] r
    simp only [collect,List.append_nil] at h
    rw [show 2*fee (x::s)+1 = 4*x.length+3 by
      change 2*(1+2*x.length)+1 = _; omega]
    exact h

def passed : List Unit → Store → Word
  | [],s => block s
  | _::ds,s => block s ++ passed ds s.tail

def remain : List Unit → Store → Store
  | [],s => s.tail
  | _::ds,s => remain ds s.tail

theorem split_store (ds : List Unit) (s : Store) :
    passed ds s ++ storeBits (remain ds s) = storeBits s := by
  induction ds generalizing s with
  | nil => exact block_append _
  | cons _ ds ih => rw [passed,remain,List.append_assoc,ih,block_append]

theorem cost_nil (s : Store) : (seek [] (storeBits s)).2 = fee s := by
  cases s <;> simp only [seek,storeBits,parse_payload] <;> rfl

theorem cost_cons (a : Unit) (ds : List Unit) (s : Store) :
    (seek (a::ds) (storeBits s)).2 = fee s + (seek ds (storeBits s.tail)).2 := by
  cases s <;> simp only [seek,storeBits,parse_payload] <;> rfl

theorem passed_le (ds : List Unit) (s : Store) :
    (passed ds s).length ≤ (seek ds (storeBits s)).2 := by
  induction ds generalizing s with
  | nil => rw [passed,cost_nil]; exact block_le _
  | cons a ds ih =>
    rw [passed,List.length_append,cost_cons]
    exact Nat.add_le_add (block_le s) (ih s.tail)

theorem fetch_tail (a : Unit) (ds : List Unit) (s : Store) :
    fetch (a::ds) s = fetch ds s.tail := by
  cases s with
  | nil => cases ds <;> rfl
  | cons => rfl

end GraphCounts.While.Reader
