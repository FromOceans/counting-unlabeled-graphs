import GraphCounts.ScalarCost

/-! Numerically polynomial exponents and factorial arguments in the marked decoder. -/
namespace GraphCounts.Arithmetic.Scalar
open Mark.Joint

structure Tiny {ι : Type} (R : ι → ℕ) (x : ι → Scalar) : Prop where
  ctrl : Controlled R x
  small : Small R x

variable {ι : Type} {R : ι → ℕ} {x y : ι → Scalar}

theorem tiny {v : ι → ℕ} (h : ∀ i, v i ≤ R i) :
    Tiny R (fun i => lit (v i)) := ⟨scalar h,_,.var,h⟩

theorem Tiny.mul (a : Tiny R x) (b : Tiny R y) :
    Tiny R (fun i => bin .mul (x i) (y i)) := by
  obtain ⟨p,hp,u⟩ := a.small
  obtain ⟨q,hq,v⟩ := b.small
  exact ⟨a.ctrl.bin b.ctrl _,_,hp.mul hq,fun i => Nat.mul_le_mul (u i) (v i)⟩

theorem Tiny.add (a : Tiny R x) (b : Tiny R y) :
    Tiny R (fun i => bin .add (x i) (y i)) := by
  obtain ⟨p,hp,u⟩ := a.small
  obtain ⟨q,hq,v⟩ := b.small
  exact ⟨a.ctrl.bin b.ctrl _,_,hp.add hq,fun i => Nat.add_le_add (u i) (v i)⟩

theorem Tiny.sub (a : Tiny R x) (b : Tiny R y) :
    Tiny R (fun i => bin .sub (x i) (y i)) := by
  obtain ⟨p,hp,u⟩ := a.small
  exact ⟨a.ctrl.bin b.ctrl _,p,hp,fun i => (Nat.sub_le _ _).trans (u i)⟩

theorem Tiny.half (a : Tiny R x) :
    Tiny R (fun i => bin .div (x i) (lit 2)) := by
  obtain ⟨p,hp,u⟩ := a.small
  exact ⟨a.ctrl.bin (constant 2) _,p,hp,fun i => (Nat.div_le_self _ _).trans (u i)⟩

theorem Tiny.pairs (a : Tiny R x) :
    Tiny R (fun i => Scalar.pairs (x i)) := by
  obtain ⟨p,hp,u⟩ := a.small
  exact ⟨a.ctrl.pairs a.small,_,hp.mul hp,fun i => Mark.choose_bits (u i)⟩

def anchor (d b : Scalar) :=
  bin .add (bin .mul b (bin .div d (lit 2))) (bin .mul d (pairs b))

theorem anchor_val (d b : Scalar) : (anchor d b).val = Decode.U d.val b.val := rfl

theorem Tiny.anchor (a : Tiny R x) (b : Tiny R y) :
    Tiny R (fun i => Scalar.anchor (x i) (y i)) :=
  (b.mul a.half).add (a.mul b.pairs)

theorem Tiny.fact (a : Tiny R x) :
    Controlled R (fun i => Scalar.fact (x i)) := a.ctrl.fact a.small

theorem Tiny.pow (a : Tiny R x) (b : Tiny R y) :
    Controlled R (fun i => power (x i) (y i)) := a.ctrl.power b.ctrl b.small

def shift (x : Scalar) := power (lit 2) x

theorem Tiny.shift (a : Tiny R x) :
    Controlled R (fun i => Scalar.shift (x i)) := (constant 2).power a.ctrl a.small

end GraphCounts.Arithmetic.Scalar
