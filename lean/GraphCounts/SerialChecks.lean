import GraphCounts.SerialProfile

/-! Small executable checks of the direct compiler and contiguous store. -/
namespace GraphCounts.SerialChecks
open Binary Stack Register

private def runTree {k : ℕ} (t : Tree (Fin k) Unit) (v : Fin k → ℕ) :=
  let z := Flat.emit t Fin.val ()
  process z.1 (storeBits (inputs v))

private def pairProgram (o : Arithmetic.Op) : Tree (Fin 2) Unit :=
  .bin o (.ret fun _ => .slot 0) (.ret fun _ => .slot 1)

private def check (x y : ℕ) :=
  [Arithmetic.Op.add,.sub,.mul,.div,.mod].all fun o =>
    let t := pairProgram o
    let z := runTree t ![x,y]
    let p := lower Fin.val () t.code
    z.1 == (o.eval x y).bits && z.2 == p.pack.length + serialWork p (inputs ![x,y])

#guard (List.range 12).all fun x => (List.range 12).all fun y => check x y
#guard (List.range 128).all fun n => (Flat.encode n).1 == n.bits
#guard (runTree (Tree.weight 0 0) ![1]).1 == [true]

private def square (i : Fin 3) :=
  let t := (Tree.newton 2 2).post (fun _ : Unit => .slot i)
  (runTree t ![4,9,16]).1

#guard (List.finRange 3).map square == [0,1,2].map Nat.bits

private def words := [0,3,0,1024,0,1].map Nat.bits

#guard (List.range 9).all fun i =>
  (seek (List.replicate i ()) (storeBits words)).1 == words[i]?.getD []

#guard (serialPrefix (fun i => ((i*i).bits,0)) 4).1 == storeBits ([0,1,4,9].map Nat.bits)

end GraphCounts.SerialChecks
