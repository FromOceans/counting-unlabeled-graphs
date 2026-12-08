import GraphCounts.TupleReduction
import Mathlib.Data.List.FinRange
import Mathlib.NumberTheory.Bertrand

/-! A bounded prime search and a canonical list of marks for the tuple decoder. -/
namespace GraphCounts.Decode
open Finset Mark.Joint

def nextTag (m : ℕ) :=
  ((List.range (2*m+1)).filter (fun x => decide (x.Prime ∧ m < x))).headD 0

theorem nextTag_spec {m : ℕ} (hm : 0 < m) :
    (nextTag m).Prime ∧ m < nextTag m ∧ nextTag m ≤ 2*m := by
  obtain ⟨q,hq,hlt,hle⟩ := Nat.exists_prime_lt_and_le_two_mul m hm.ne'
  let l := (List.range (2*m+1)).filter (fun x => decide (x.Prime ∧ m < x))
  have mem (x) : x ∈ l ↔ x ≤ 2*m ∧ x.Prime ∧ m < x := by
    simp [l,Nat.lt_succ_iff]
  have h : l.headD 0 ∈ l := by
    have hq' := (mem q).mpr ⟨hle,hq,hlt⟩
    generalize l = t at hq' ⊢
    cases t with
    | nil => simp at hq'
    | cons => simp
  exact ⟨((mem _).mp h).2.1,((mem _).mp h).2.2,((mem _).mp h).1⟩

def primeTag (B i : ℕ) := nextTag (B^(2^i))

variable {B k D : ℕ}

theorem primeTag_spec (hb : 2 ≤ B) (i : ℕ) :
    (primeTag B i).Prime ∧ B^(2^i) < primeTag B i ∧ primeTag B i ≤ 2*B^(2^i) :=
  nextTag_spec (by positivity)

theorem primeTag_mono (hb : 2 ≤ B) : StrictMono (primeTag B) := by
  apply strictMono_nat_of_lt_succ
  intro i
  have h : 2 ≤ B^(2^i) := hb.trans (Nat.le_self_pow (by positivity) _)
  apply lt_of_le_of_lt _ (primeTag_spec hb (i+1)).2.1
  rw [pow_succ,pow_mul,sq]
  exact (primeTag_spec hb i).2.2.trans (Nat.mul_le_mul_right _ h)

theorem primeTag_window (hb : 2 ≤ B) (hg : (D+1)*2^k ≤ B) :
    TagWindow (primeTag B) k B D :=
  ⟨hg,fun i _ => ⟨(primeTag_spec hb i).2.1.le,(primeTag_spec hb i).2.2⟩⟩

def indices (k : ℕ) := List.finRange k
def planMarks (k : ℕ) (p : ℕ → ℕ) :=
  (1 :: 2 :: ((indices k).map (fun i => p i.val) ++ (indices k).map (groupScale p))).dedup

theorem planMarks_pos (hb : 2 ≤ B) (d : ℕ) (hd : d ∈ planMarks k (primeTag B)) :
    0 < d := by
  simp only [planMarks,List.mem_dedup,List.mem_cons,List.mem_append,List.mem_map] at hd
  rcases hd with rfl | rfl | ⟨i,_,rfl⟩ | ⟨i,_,rfl⟩
  · decide
  · decide
  · exact (primeTag_spec hb _).1.pos
  · unfold groupScale tagProduct
    apply Finset.prod_pos
    exact fun i _ => (primeTag_spec hb i).1.pos

variable (n : Fin k → ℕ)

def totalSize := ((indices k).map n).sum
def planBase := (2*(totalSize n)^2+1)*2^k + totalSize n + 2
def tagsFor := primeTag (planBase n)
def planSize := mergedSize (tagsFor n) n (indices k)
def tupleQueries := allQueries (planMarks k (tagsFor n)) (planSize n)
  (2*(planSize n * planSize n)+1)

def Target.recoverTuples (u : Target k) (v : ↥(tupleQueries n) → ℕ) :=
  u.countTuples (tagsFor n) (indices k) n (planMarks k (tagsFor n)) v

theorem Target.recoverTuples_correct (u : Target k) (v : ↥(tupleQueries n) → ℕ)
    (hv : ∀ i, v i = a i.val) : u.recoverTuples n v = (u.tuples n).card := by
  have hb : 2 ≤ planBase n := by unfold planBase; omega
  have ha (i : Fin k) : i ∈ indices k := by simp [indices]
  have large (i : Fin k) : totalSize n < tagsFor n i := by
    apply lt_of_le_of_lt _ (primeTag_spec hb i).2.1
    exact le_trans (show totalSize n ≤ planBase n by unfold planBase; omega)
      (Nat.le_self_pow (by positivity) _)
  have bound (i : Fin k) : n i ≤ totalSize n :=
    List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.mpr ⟨i,ha i,rfl⟩)
  apply u.countTuples_correct (B := planBase n) (r := totalSize n)
    (fun i _ => (primeTag_spec hb i).1) (primeTag_mono hb).injective.injOn
    (indices k) (List.nodup_finRange k) ha large
    (primeTag_window hb (by unfold planBase; omega)) bound
    (List.nodup_dedup _) (planMarks_pos hb) _ _ _ _ v hv
  · simp
  · simp
  · intro i
    exact List.mem_dedup.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append_left _ (List.mem_map.mpr ⟨i,ha i,rfl⟩))))
  · intro i
    exact List.mem_dedup.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append_right _ (List.mem_map.mpr ⟨i,ha i,rfl⟩))))

end GraphCounts.Decode

namespace GraphCounts.Decode

theorem planMarks_length (k : ℕ) (p : ℕ → ℕ) :
    (planMarks k p).length ≤ 2*k + 2 := by
  unfold planMarks
  apply le_trans (List.dedup_sublist _).length_le
  simp only [List.length_cons,List.length_append,List.length_map,indices,List.length_finRange]
  omega

end GraphCounts.Decode
