import GraphCounts.NewtonTrace
import GraphCounts.FamilyLinear

/-! Generate both passes of the Newton compiler using only bounded
indexed concatenation, binary literals and explicit register addresses. -/
namespace GraphCounts.While.Params
open Flat Flat.NewtonLayout Binary
variable {X : Type} {C : Params X}
variable {x d D k i : X → ℕ} {v : X → ℕ → Ref}

theorem Small.tri (a : C.Small k) : C.Small (fun z => tri (k z)) :=
  (a.mul a.succ).div (Small.const C 2)

theorem Small.entry (a : C.Small d) (b : C.Small D) (c : C.Small k) :
    C.Small (fun z => NewtonLayout.entry (d z) (D z) (k z)) :=
  a.add (b.tri.sub c.tri)

theorem Small.leave (a : C.Small d) (b : C.Small D) (c : C.Small k) :
    C.Small (fun z => leave (d z) (D z) (k z)) :=
  (a.add b.tri).add (c.mul (c.add (Small.const C 2)))

theorem Usable.equal {r s : X → Ref} (a : C.Small k) (b : C.Small D)
    (h : C.Usable r) (g : C.Usable s) :
    C.Usable (fun z => if k z = D z then r z else s z) := by
  have t := Usable.zero ((a.sub b).add (b.sub a)) h g
  have e (z : X) : k z-D z+(D z-k z) = 0 ↔ k z = D z := by omega
  simpa only [e] using t

theorem Refs.row (h : C.Refs v) (a : C.Small d) (b : C.Small D) (c : C.Small k) :
    C.Refs (fun z => row (d z) (D z) (v z) (k z)) := by
  intro Y E u t i p
  exact Usable.equal (t.small c) (t.small b) (h t p)
    (((t.small (a.entry b c.succ)).add p).result)

theorem Refs.coef (h : C.Refs v) (a : C.Small d) (b : C.Small D) (c : C.Small k) :
    C.Usable (fun z => coefficient (d z) (D z) (v z) (k z)) :=
  Usable.zero c ((h.row a b (Small.const _ 0)).atIndex (Small.const _ 0))
    (((a.leave b c).sub (Small.const C 1)).result)

theorem Refs.front (h : C.Refs v) (a : C.Small d) (b : C.Small D) (c : C.Small k) :
    C.Easy (fun z => front (d z) (D z) (v z) (k z)) :=
  diff_easy c (a.entry b c) (h.row a b c)

theorem Refs.rear (h : C.Refs v) (p : C.Small x) (a : C.Small d) (b : C.Small D)
    (c : C.Small k) : C.Easy (fun z => rear (x z) (d z) (D z) (v z) (k z)) := by
  have u := c.sub (Small.const _ 1)
  have t : C.Refs (fun z j => coefficient (d z) (D z) (v z) (k z-1-j)) := by
    intro Y E f g i hi
    exact (h.pull g).coef (g.small a) (g.small b) ((g.small u).sub hi)
  exact back_easy p c (a.leave b u) ((h.row a b c).atIndex (Small.const _ 0)) t

theorem Refs.newton (h : C.Refs v) (p : C.Small x) (a : C.Small d) (b : C.Small D) :
    C.Easy (fun z => bits (x z) (d z) (D z) (v z) (D z)) := by
  have t := h.pull (projection b)
  have j := index_small b
  have c := b.weaken b
  have l := concat b (t.front (a.weaken b) c (c.sub j))
  have r := concat b (t.rear (p.weaken b) (a.weaken b) c j.succ)
  exact l.append r

end GraphCounts.While.Params
