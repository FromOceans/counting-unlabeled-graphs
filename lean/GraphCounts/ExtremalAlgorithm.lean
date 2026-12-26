import GraphCounts.PrimeSearch
import GraphCounts.PairAlgorithm
import GraphCounts.CertifiedRecovery

/-! Generate both endpoints once per column and decode using only
the selected graph observations. No external bounds are required. -/
namespace GraphCounts.BitLayer.Extremal

def makeTable (n : ℕ) (f : Table) :=
  Array.ofFn (fun d : Fin (n+1) => rowOf (d.val+1) (f d.val))

def cached (rows : Array (Array ℕ)) : Table :=
  fun d k => atIdx (rows[d]?.getD #[]) k

theorem cached_eq {n d k : ℕ} (f : Table) (a : d ≤ n) (b : k ≤ d) :
    cached (makeTable n f) d k = f d k := by
  have g : d < n+1 := by omega
  simp only [cached,makeTable,Array.getElem?_ofFn, g, ↓reduceDIte, Option.getD_some]
  exact read_row _ (by omega)

def run (n : ℕ) (o : ℕ → ℕ) :=
  decode (trim (cached (makeTable n minExponent)) (cached (makeTable n cap))) o n

theorem run_ok {n : ℕ} {o : ℕ → ℕ}
    (h : ∀ N, Needed minExponent cap n N → o N = Triangle.query N) :
    run n o = a n := by
  apply recover
  · intro d a k p b
    rw [cached_eq _ a b,cached_eq _ a b]
    exact ⟨lower_ok _ _,cap_ok d k p⟩
  · intro N u
    obtain ⟨d,a,i,b,j,t,l,r,e⟩ := u
    rw [cached_eq _ a b] at l r
    exact h N ⟨d,a,i,b,j,t,l,r,e⟩

def fromPrefix (n : ℕ) (v : Fin (Triangle.baseOrder (n+1)) → Bool) :=
  run n (fun N => if h : N < Triangle.baseOrder (n+1) then (v ⟨N,h⟩).toNat else 0)

theorem exact_recovery (n : ℕ) (v : Fin (Triangle.baseOrder (n+1)) → Bool)
    (h : ∀ i, Needed minExponent cap n i.val → (v i).toNat = Triangle.query i.val) :
    fromPrefix n v = a n := by
  apply run_ok
  intro N u
  rw [dif_pos (needed_lt u)]
  exact h _ u

end GraphCounts.BitLayer.Extremal
