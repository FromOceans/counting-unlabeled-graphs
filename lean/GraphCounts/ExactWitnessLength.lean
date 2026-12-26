import GraphCounts.ExpTapeClock

/-! Normalize the certificate length to an exact exponential.
The extra bits are required to be zero, so acceptance and the exact
number of witnesses both survive the change. -/
namespace GraphCounts.WordTape
open While While.Params Binary Mark.Joint Padding
variable {q r : ℕ → ℕ}

def extendTest (room : ∀ x, q (scale x) ≤ r (scale x)) (P : Sample q → Prop) (z : Sample r) :=
  fits (room z.1) (fun w => P ⟨z.1,w⟩) z.2

theorem extend_check (b : NatPolynomial q) (c : NatPolynomial r)
    (room : ∀ x, q (scale x) ≤ r (scale x))
    {P : Sample q → Prop} (h : (binaryCert b).Checks P) :
    (binaryCert c).Checks (extendTest room P) := by
  let u : Sample r → Sample q := fun z => ⟨z.1,restrictBits (room z.1) z.2⟩
  let C := binaryCert c
  have w : C.Easy (fun z => List.ofFn z.2) := argument C true
  have s := Preserves.small (first_input c) scale_small
  have l := s.poly b
  have t := s.poly c
  have e : C.Easy (fun z => List.ofFn (u z).2) := by
    have z := w.first l (fun z => by rw [List.length_ofFn]; exact room _)
    simpa only [take_bits (room _)] using z
  obtain ⟨f,a,d⟩ := h
  have v : C.Checks (fun z => P (u z)) :=
    ⟨_,Preserves.small (Padding.relabel b c u (fun _ => rfl) e) a,fun z => d _⟩
  refine Checks.and v ?_
  apply all_fin t
  have i := index_small t
  refine ((l.weaken t).le i).imp ?_
  apply ((w.weaken t).bit i).not.congr
  intro z
  simp

theorem extend_number (room : ∀ x, q (scale x) ≤ r (scale x)) (P : Sample q → Prop) (x : Word) :
    number (extendTest room P) x = number P x :=
  Nat.card_congr (restrictEquiv (room x) (fun w => P ⟨x,w⟩))

theorem uniform_room (b : NatPolynomial q) :
    ∃ c, ∀ x, q (scale x) ≤ ticks c (scale x) := by
  obtain ⟨c,h⟩ := exp_bound b
  exact ⟨c,fun x => (h x).trans_eq (ticks_eq c x).symm⟩

def CountingE (f : Word → ℕ) :=
  ∃ (c : ℕ) (P : Sample (ticks c) → Prop), CheckE P ∧ ∀ x, f x = number P x

def ExistsE (L : Word → Prop) :=
  ∃ (c : ℕ) (P : Sample (ticks c) → Prop), CheckE P ∧ ∀ x, L x ↔ ∃ w, P ⟨x,w⟩

theorem counting_iff (f : Word → ℕ) : CountingE f ↔ SharpE f := by
  constructor
  · rintro ⟨c,P,v,e⟩
    exact ⟨_,ticks_poly c,P,(check_iff (ticks_poly c) P).mp v,e⟩
  · rintro ⟨q,b,P,v,e⟩
    obtain ⟨c,h⟩ := uniform_room b
    exact ⟨c,extendTest h P,(check_iff (ticks_poly c) _).mpr (extend_check b (ticks_poly c) h v),
      fun x => (e x).trans (extend_number h P x).symm⟩

theorem number_pos (P : Sample q → Prop) (x : Word) :
    0 < number P x ↔ ∃ w, P ⟨x,w⟩ := by
  rw [number,Nat.card_pos_iff]
  simp
  intros
  infer_instance

theorem exists_iff (L : Word → Prop) : ExistsE L ↔ NondetE L := by
  constructor
  · rintro ⟨c,P,v,e⟩
    exact ⟨_,ticks_poly c,P,(check_iff (ticks_poly c) P).mp v,e⟩
  · rintro ⟨q,b,P,v,e⟩
    obtain ⟨c,h⟩ := uniform_room b
    refine ⟨c,extendTest h P,(check_iff (ticks_poly c) _).mpr (extend_check b (ticks_poly c) h v),
      fun x => ?_⟩
    rw [← number_pos,extend_number,number_pos,e]

end GraphCounts.WordTape
