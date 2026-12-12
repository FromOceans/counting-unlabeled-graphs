import GraphCounts.JointCount

/-! Universal tests for the free predicates, in common-domain coordinates.
The variable assignment is (u,v,z,unused,x,y). Slots compare pairs of these
variables. The reference order and the second successor read use (u,v). -/
namespace GraphCounts.Tableau.Tape.GridClause.Layout.Joint.Source
open Finset
variable {A Q : Type} {d : ℕ}

inductive Slot | ref | xy | yx | xz | zy
  deriving DecidableEq, Fintype

def left : Slot → Fin 6
  | .ref => 0 | .xy | .xz => 4 | .yx => 5 | .zy => 2

def right : Slot → Fin 6
  | .ref => 1 | .xy | .zy => 5 | .yx => 4 | .xz => 2

inductive Bit (A Q : Type)
  | src (i : Atom A Q)
  | lt (i : Slot)
  | eq (i j : Fin 6)
  | next
  deriving Fintype

def rules (f : Atom A Q → Bool) (l : Slot → Bool) (e : Fin 6 → Fin 6 → Bool) (n : Bool) :=
  (∃! a, f (.input a) = true) ∧
  (∃! c, f (.current c) = true) ∧
  (∀ c, f (.source c) = f (.current c) ∧ f (.target c) = f (.current c)) ∧
  f .firstPos = f .firstTime ∧
  f .stay = e 4 5 ∧
  (f .right = true ↔ f .nextTime = true ∨ f .lastTime = true ∧ e 4 5 = true) ∧
  (e 0 5 = true → e 1 4 = true →
    (f .left = true ↔ n = true ∨ f .firstTime = true ∧ e 4 5 = true)) ∧
  (e 0 4 = true → e 1 5 = true → f .nextTime = n) ∧
  (∀ i, e 0 (left i) = true → e 1 (right i) = true → l i = l .ref) ∧
  (e 4 5 = true → l .xy ≠ true) ∧
  (e 4 5 ≠ true → l .xy = true ∨ l .yx = true) ∧
  (l .xz = true → l .zy = true → l .xy = true) ∧
  (f .firstTime = true → l .yx ≠ true) ∧
  (f .lastTime = true → l .xy ≠ true) ∧
  (f .nextTime = true → l .xy = true) ∧
  (f .nextTime = true → l .xz = true → l .zy ≠ true)

def allow (v : Bit A Q → Bool) :=
  rules (fun i => v (.src i)) (fun i => v (.lt i)) (fun i j => v (.eq i j)) (v .next)

abbrev PairFn (d : ℕ) (α : Type) := Fin (d+1) → Fin (d+1) → α
variable (f : PairFn d (Atom A Q → Bool)) (l : Slot → PairFn d Bool) (n : PairFn d Bool)

def localTests := ∀ x y z u v : Fin (d+1),
  let a : Fin 6 → Fin (d+1) := ![u,v,z,x,x,y]
  rules (f x y) (fun i => l i (a (left i)) (a (right i)))
    (fun i j => decide (a i = a j)) (n u v)

def mark : Markers (d+1) where
  first := univ.filter fun x => f x x .firstTime = true
  last := univ.filter fun x => f x x .lastTime = true
  succ := univ.filter fun p => f p.1 p.2 .nextTime = true

def rel (p : PairFn d Bool) : Binary (d+1) := univ.filter fun a => p a.1 a.2 = true

@[simp] theorem mem_rel (p : PairFn d Bool) (x y) : (x,y) ∈ rel p ↔ p x y = true := by
  simp [rel]

def uniform := ∀ x y, f x y .firstTime = f x x .firstTime ∧
  f x y .lastTime = f x x .lastTime ∧ ∀ a, f x y (.input a) = f x x (.input a)

def sizes := (mark f).first.card = 1 ∧ (mark f).last.card = 1 ∧ (mark f).succ.card = d

theorem copies (h : localTests f l n) :
    (∀ i, l i = l .ref) ∧ (∀ x y, n x y = f x y .nextTime) := by
  have eq (x y z u v) := (h x y z u v).2.2.2.2.2.2.2.2.1
  constructor
  · intro i
    funext x y
    cases i with
    | ref => rfl
    | xy => exact eq x y x x y .xy (by simp [left]) (by simp [right])
    | yx => exact eq y x x x y .yx (by simp [left]) (by simp [right])
    | xz => exact eq x x y x y .xz (by simp [left]) (by simp [right])
    | zy => exact eq y y x x y .zy (by simp [left]) (by simp [right])
  · intro x y
    exact ((h x y x x y).2.2.2.2.2.2.2.1 (by simp) (by simp)).symm

theorem ordered (h : localTests f l n) (un : uniform f) (sz : sizes f) :
    StrictOrderTable (rel (l .ref)) ∧ (mark f).Valid (rel (l .ref)) := by
  have a (x y z) := (h x y z x y).2.2.2.2.2.2.2.2.2
  have b (x y z) := a x y z
  simp only [left,right,Ne,decide_eq_true_eq,
    (copies f l n h).1,(un _ _).1,(un _ _).2.1] at b
  refine ⟨⟨?_,?_,?_⟩,sz.1,sz.2.1,sz.2.2,?_,?_,?_,?_⟩
  · intro x
    exact fun e => (b x x x).1 rfl ((mem_rel _ _ _).mp e)
  · intro x z y
    simpa only [mem_rel] using (b x y z).2.2.1
  · intro x y ne
    simpa only [mem_rel] using (b x y x).2.1 (by simpa using ne)
  · intro x hx y hy
    exact (b x y x).2.2.2.1 (mem_filter.mp hx).2 ((mem_rel _ _ _).mp hy)
  · intro x hx y hy
    exact (b x y x).2.2.2.2.1 (mem_filter.mp hx).2 ((mem_rel _ _ _).mp hy)
  · intro x y e
    exact (mem_rel _ _ _).mpr ((b x y x).2.2.2.2.2.1 (mem_filter.mp e).2)
  · intro x y z e g k
    exact (b x y z).2.2.2.2.2.2 (mem_filter.mp e).2
      ((mem_rel _ _ _).mp g) ((mem_rel _ _ _).mp k)


open scoped Classical in
noncomputable def pattern (w : Data A Q d) (b : Markers (d+1)) :
    PairFn d (Atom A Q → Bool) := fun x y i =>
  original w.1 w.2 b i (fun a => if a.val = 4 then x else y)

theorem recover (h : localTests f l n) (un : uniform f) :
    ∃ w : Data A Q d, f = pattern w (mark f) := by
  classical
  choose input hi using fun x => ExistsUnique.exists ((h x x x x x).1)
  choose rows hr using fun x y => ExistsUnique.exists ((h x y x x x).2.1)
  refine ⟨(input,rows),?_⟩
  funext x y i
  have a := h x y x y x
  have b := a.2.2.2.2.2.2.1 (by simp) (by simp)
  have c (v) : f x y (.current v) = true ↔ v = rows x y :=
    ⟨fun e => (h x y x x x).2.1.unique e (hr x y),by rintro rfl; exact hr x y⟩
  have t (v) : f x x (.input v) = true ↔ v = input x :=
    ⟨fun e => (h x x x x x).1.unique e (hi x),by rintro rfl; exact hi x⟩
  apply Bool.eq_iff_iff.mpr
  cases i <;> simp [pattern,original,stored,mark,Markers.move,a.2.2.2.1,
    a.2.2.2.2.1,a.2.2.2.2.2.1,b,(copies f l n h).2,(a.2.2.1 _).1,
    (a.2.2.1 _).2,(un x y).1,(un x y).2.1,(un x y).2.2,c,t]

theorem sound (h : localTests f l n) (un : uniform f) (sz : sizes f) :
    ∃ (s : Order d) (w : Data A Q d), f = pattern w (markers s.property) ∧
      ∀ i, rel (l i) = s.val := by
  obtain ⟨strict,valid⟩ := ordered f l n h un sz
  obtain ⟨w,hw⟩ := recover f l n h un
  rw [(markers_valid_iff strict _).mp valid] at hw
  exact ⟨⟨_,strict⟩,w,hw,fun i => congrArg rel ((copies f l n h).1 i)⟩


def table (s : Binary (d+1)) : PairFn d Bool := fun x y => decide ((x,y) ∈ s)

@[simp] theorem rel_table (s : Binary (d+1)) : rel (table s) = s := by
  ext ⟨x,y⟩
  simp [table]

@[simp] theorem table_rel (p : PairFn d Bool) : table (rel p) = p := by
  funext x y
  simp [table]

@[simp] theorem mark_pattern (w : Data A Q d) (b : Markers (d+1)) :
    mark (pattern w b) = b := by
  cases b
  simp [mark,pattern,original,Finset.filter_mem_eq_inter]

theorem complete (w : Data A Q d) (s : Order d) :
    sizes (pattern w (markers s.property)) ∧
    localTests (pattern w (markers s.property)) (fun _ => table s.val)
      (table (markers s.property).succ) := by
  classical
  obtain ⟨hf,hl,hs,first,last,succ,gap⟩ := markers_valid s.property
  refine ⟨by simpa only [sizes,mark_pattern] using And.intro hf (And.intro hl hs),?_⟩
  intro x y z u v
  refine ⟨⟨w.1 x,by simp [pattern,original],by simp [pattern,original]⟩,
    ⟨w.2 x y,by simp [pattern,original,stored],by simp [pattern,original,stored]⟩,
    fun _ => ⟨rfl,rfl⟩,rfl,by simp [pattern,original,Markers.move],?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [pattern,original,Markers.move]
  · simp [pattern,original,Markers.move,table]
    rintro rfl rfl
    rfl
  · simp [pattern,original,table]
    rintro rfl rfl
    rfl
  · intro i a b
    simp only [decide_eq_true_eq] at a b
    exact congrArg₂ (table s.val) a.symm b.symm
  · simpa [left,right,table] using (show x = y → (x,y) ∉ s.val from
      fun e => e ▸ s.property.irrefl x)
  · simpa [left,right,table] using s.property.total x y
  · simpa [left,right,table] using s.property.trans x z y
  · simpa [left,right,table,pattern,original] using (fun h => first x h y)
  · simpa [left,right,table,pattern,original] using (fun h => last x h y)
  · simpa [left,right,table,pattern,original] using succ x y
  · simpa [left,right,table,pattern,original] using gap x y z

end GraphCounts.Tableau.Tape.GridClause.Layout.Joint.Source
