import GraphCounts.OrderWork

/-! Once a leading prime was matched, every remaining prime sits
below two factors when we index the next histogram by the tail. -/
namespace GraphCounts.BitLayer.OnePass.Cut
open Finset

def deepBins (X : ℕ) := (bins X).filter fun t =>
  ∀ p : Fin (t+1), Nat.Prime p.val → p.val ∣ t → p.val * (p.val*t) ≤ X

def Deep (X : ℕ) (H : History) :=
  ∀ w ∈ H, ∀ y ∈ w, y*w.prod ≤ X

abbrev DeepBucket (X n : ℕ) := ↥(deepBins X) → Fin (n+1)

def deepPack (X n : ℕ) (H : History) : DeepBucket X n := fun t =>
  pack X n H ⟨t.val,(mem_filter.mp t.property).1⟩

variable {X n p : ℕ} {H J : History} {q : Word}

theorem deeper (h : Small X n H) (p : ℕ) : Deep X (ties p H) := by
  intro w hw y hy
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hw
  obtain ⟨a,b,c⟩ := h.ok _ (List.mem_filter.mp hu).1
  cases u with
  | nil => contradiction
  | cons x u =>
    exact (Nat.mul_le_mul_right u.prod ((List.pairwise_cons.mp a.2).1 y hy)).trans c

theorem deep_filter (h : Deep X H) (f : Word → Bool) : Deep X (H.filter f) :=
  fun _ hw => h _ (List.mem_filter.mp hw).1

theorem deep_tail (h : Small X n H) (d : Deep X H) {t : ℕ} (e : t ∈ tails H) :
    t ∈ deepBins X := by
  refine mem_filter.mpr ⟨tail_mem h e,?_⟩
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp e)
  obtain ⟨a,b,_⟩ := h.ok w hw
  cases w with
  | nil => contradiction
  | cons x w =>
    intro y hy dy
    have r := prime_factor (tail_valid a) hy dy
    have u : y.val ≤ x := (List.pairwise_cons.mp a.2).1 _ r
    exact (Nat.mul_le_mul_left y.val (Nat.mul_le_mul_right w.prod u)).trans
      (d _ hw y.val (List.mem_cons.mpr (.inr r)))

theorem deep_unpack (h : Small X n H) (g : Small X n J) (d : Deep X H) (b : Deep X J)
    (e : deepPack X n H = deepPack X n J) : pack X n H = pack X n J := by
  funext t
  by_cases v : t.val ∈ deepBins X
  · exact congrFun e ⟨t.val,v⟩
  · simp only [pack,Multiset.count_eq_zero_of_notMem (fun a => v (deep_tail h d a)),
      Multiset.count_eq_zero_of_notMem (fun a => v (deep_tail g b a))]

abbrev DeepCode (X n : ℕ) (q : Word) :=
  Fin (q.length+1) → DeepBucket X n × DeepBucket X n

def deepEncode (X n : ℕ) : (q : Word) → History → DeepCode X n q
  | [],H => fun _ => (deepPack X n H,deepPack X n H)
  | p::q,H => Fin.cases (deepPack X n H,deepPack X n (rest p H))
      (deepEncode X n q (ties p H))

theorem deep_answers (a : left q H) (b : left q J) (h : Small X n H)
    (g : Small X n J) (d : Deep X H) (c : Deep X J)
    (e : deepEncode X n q H = deepEncode X n q J) : encode X n q H = encode X n q J := by
  induction q generalizing H J with
  | nil =>
    have z := deep_unpack h g d c (congrArg Prod.fst (congrFun e 0))
    simp [encode,z]
  | cons p q ih =>
    have r := deep_unpack h g d c (congrArg Prod.fst (congrFun e 0))
    have t := deep_unpack (small_rest h p) (small_rest g p) (deep_filter d _)
      (deep_filter c _) (congrArg Prod.snd (congrFun e 0))
    have w := ih (tied_left a) (tied_left b) (small_ties h a) (small_ties g b)
      (deeper h p) (deeper g p) (funext fun j => congrFun e j.succ)
    rw [encode,encode,r,t,w]

end GraphCounts.BitLayer.OnePass.Cut
