import UT3.Plain

/-! Quantification over actual strategies. A policy may read the number
of plies left after the current move, as well as the current board. It
must choose a legal move whenever one exists. The policies below are
mathematical choices, not part of the native certificate evaluator. -/
namespace UT3

abbrev Policy := (n : Nat) → (b : Plain) → b.moves ≠ [] → {m : Move // m ∈ b.moves}

def Wins (A B : Policy) : Nat → Bool → Plain → Prop
  | 0, _, b => b.won true = true
  | n+1, x, b =>
    b.won true = true ∨
    (b.won false = false ∧ ∃ h : b.moves ≠ [],
      Wins A B n (!x) (b.play x (((if x then A else B) n b h).val)))

def good (x : Bool) (n : Nat) (b : Plain) (m : Move) : Prop :=
  if x then Can n false (b.play true m)
  else ¬ Can n true (b.play false m)

noncomputable def best (x : Bool) : Policy := by
  classical
  intro n b h
  by_cases p : ∃ m ∈ b.moves, good x n b m
  · exact ⟨p.choose,p.choose_spec.1⟩
  · exact ⟨b.moves.head h,List.head_mem h⟩

theorem best_good {x : Bool} {n : Nat} {b : Plain} (h : b.moves ≠ [])
    (p : ∃ m ∈ b.moves, good x n b m) : good x n b (best x n b h).val := by
  unfold best
  simp only [dite_eq_left p]
  exact p.choose_spec.2

theorem x_strategy {n : Nat} {x : Bool} {b : Plain}
    (h : Can n x b) (B : Policy) : Wins (best true) B n x b := by
  induction n generalizing x b with
  | zero => exact h
  | succ n ih =>
    rw [Can] at h
    rw [Wins]
    rcases h with h | ⟨ho,hm,h⟩
    · exact Or.inl h
    right
    refine ⟨ho,hm,ih ?_⟩
    cases x
    · exact h _ (B n b hm).property
    · exact best_good (x:=true) (n:=n) hm h

theorem o_strategy {n : Nat} {x : Bool} {b : Plain}
    (h : ¬ Can n x b) (A : Policy) : ¬ Wins A (best false) n x b := by
  induction n generalizing x b with
  | zero => exact h
  | succ n ih =>
    rw [Can] at h
    rw [Wins]
    rintro (hw | ⟨ho,hm,hw⟩)
    · exact h (Or.inl hw)
    apply ih _ hw
    cases x
    · have p : ∃ m ∈ b.moves, good false n b m := by
        apply Classical.byContradiction
        intro bad
        apply h
        refine Or.inr ⟨ho,hm,?_⟩
        intro m mem
        exact Classical.byContradiction (fun nh => bad ⟨m,mem,nh⟩)
      exact best_good hm p
    · intro ha
      exact h (Or.inr ⟨ho,hm,(A n b hm).val,(A n b hm).property,ha⟩)

theorem minimax (n : Nat) (x : Bool) (b : Plain) :
    Can n x b ↔ ∃ A : Policy, ∀ B : Policy, Wins A B n x b := by
  constructor
  · exact fun h => ⟨best true,x_strategy h⟩
  · rintro ⟨A,h⟩
    exact Classical.byContradiction fun hn => o_strategy hn A (h (best false))

/-- Supply one strategy for X that wins within 43 plies against every
opponent, and one for O that stops every earlier win by X. -/
def Strategic43 : Prop :=
  (∃ A : Policy, ∀ B : Policy, Wins A B 43 true start) ∧
  (∃ B : Policy, ∀ A : Policy, ∀ n < 43, ¬ Wins A B n true start)

theorem strategic_of_exact (given : Exact 43) : Strategic43 := by
  have same (n : Nat) : Force n true empty ↔ Can n true start := by
    rw [plain_equiv n true empty,view_start]
  refine ⟨(minimax 43 true start).mp ((same 43).mp given.1),best false,?_⟩
  intro A n hn
  exact o_strategy (fun hc => given.2 n hn ((same n).mpr hc)) A

end UT3
