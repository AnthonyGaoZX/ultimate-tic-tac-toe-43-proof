import UT3.Strategy

/-! A player can use the complete move history (newest first).
No strategy receives the observer's stopping time as an argument.
The same defence therefore witnesses the lower bound at every horizon. -/
namespace UT3

abbrev Player := List Move → (b : Plain) → b.moves ≠ [] → {m : Move // m ∈ b.moves}

def WonBy (A B : Player) : Nat → Bool → Plain → List Move → Prop
  | 0, _, b, _ => b.won true = true
  | n+1, x, b, past =>
    b.won true = true ∨
    (b.won false = false ∧ ∃ h : b.moves ≠ [],
      let m := ((if x then A else B) past b h).val
      WonBy A B n (!x) (b.play x m) (m :: past))

theorem extend_observation (A B : Player) {n k : Nat} {x : Bool}
    {b : Plain} {past : List Move} (le : n ≤ k) (h : WonBy A B n x b past) :
    WonBy A B k x b past := by
  induction n generalizing k x b past with
  | zero =>
    cases k with
    | zero => exact h
    | succ k => rw [WonBy]; exact Or.inl h
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [WonBy] at h ⊢
      rcases h with win | ⟨ho,hm,w⟩
      · exact Or.inl win
      exact Or.inr ⟨ho,hm,ih (Nat.le_of_succ_le_succ le) w⟩

noncomputable def playTo (x : Bool) (target : Nat) : Player :=
  fun past b h => best x (target - (past.length + 1)) b h

theorem x_history {n : Nat} {x : Bool} {b : Plain} {past : List Move}
    {target : Nat} (ht : target = past.length + n) (h : Can n x b) (B : Player) :
    WonBy (playTo true target) B n x b past := by
  induction n generalizing x b past with
  | zero => exact h
  | succ n ih =>
    rw [Can] at h
    rw [WonBy]
    rcases h with h | ⟨ho,hm,h⟩
    · exact Or.inl h
    refine Or.inr ⟨ho,hm,ih (by simp only [List.length_cons]; omega) ?_⟩
    cases x
    · exact h _ (B past b hm).property
    · have left : target - (past.length + 1) = n := by omega
      simp only [↓reduceIte,playTo,left]
      exact best_good (x:=true) (n:=n) hm h

theorem o_history {n : Nat} {x : Bool} {b : Plain} {past : List Move}
    {target : Nat} (ht : target = past.length + n) (h : ¬ Can n x b) (A : Player) :
    ¬ WonBy A (playTo false target) n x b past := by
  induction n generalizing x b past with
  | zero => exact h
  | succ n ih =>
    rw [Can] at h
    rw [WonBy]
    rintro (hw | ⟨ho,hm,hw⟩)
    · exact h (Or.inl hw)
    refine ih (by simp only [List.length_cons]; omega) ?_ hw
    cases x
    · have p : ∃ m ∈ b.moves, good false n b m := by
        apply Classical.byContradiction
        intro bad
        apply h
        refine Or.inr ⟨ho,hm,?_⟩
        intro m mem
        exact Classical.byContradiction (fun nh => bad ⟨m,mem,nh⟩)
      have left : target - (past.length + 1) = n := by omega
      simp only [Bool.false_eq_true,↓reduceIte,playTo,left]
      exact best_good hm p
    · intro ha
      exact h (Or.inr ⟨ho,hm,(A past b hm).val,(A past b hm).property,ha⟩)

def Sharp43 : Prop :=
  ∃ A B : Player,
    (∀ defence : Player, WonBy A defence 43 true start []) ∧
    (∀ attack : Player, ∀ n < 43, ¬ WonBy attack B n true start []) ∧
    WonBy A B 43 true start [] ∧ ¬ WonBy A B 42 true start []

theorem sharp_of_exact (given : Exact 43) : Sharp43 := by
  have same (n : Nat) : Force n true empty ↔ Can n true start := by
    rw [plain_equiv n true empty,view_start]
  have hi : ∀ D, WonBy (playTo true 43) D 43 true start [] :=
    x_history rfl ((same 43).mp given.1)
  have lo : ∀ A, ¬ WonBy A (playTo false 42) 42 true start [] :=
    o_history rfl (fun h => given.2 42 (by decide) ((same 42).mpr h))
  refine ⟨playTo true 43, playTo false 42, hi, ?_, hi _, lo _⟩
  intro A n hn won
  exact lo A (extend_observation _ _ (by omega) won)

end UT3
