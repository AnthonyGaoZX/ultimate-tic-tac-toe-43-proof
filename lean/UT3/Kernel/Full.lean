import UT3.Kernel.Launch

/-! The exact value under the open rules, without certificates or external computation. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical


theorem upper : Force 43 true empty := by
  rw [plain_equiv,view_start]
  exact Attack.win

/-- Standard minimax, counting individual marks starting at 1. -/
theorem exact43 : Exact 43 :=
  ⟨upper,fun _ lt w => lower (w.weaken (by omega))⟩

/-- The same statement using only functions on 9 × 9 cells. -/
theorem plain43 : Can 43 true start ∧ ∀ n < 43, ¬ Can n true start := by
  have eq (n : Nat) : Force n true empty ↔ Can n true start := by
    rw [plain_equiv,view_start]
  exact ⟨Attack.win,fun n lt h => exact43.2 n lt ((eq n).mpr h)⟩

/-- A pair of strategies against arbitrary opponents, including players
that condition on the entire ordered history. -/
theorem sharp43 : Sharp43 := sharp_of_exact exact43

#print axioms upper
#print axioms exact43
#print axioms plain43
#print axioms sharp43

end
end UT3.Kernel
