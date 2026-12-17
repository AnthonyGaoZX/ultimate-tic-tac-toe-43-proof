import Triples.Rim
import Triples.Support

namespace Triples
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000

namespace Switch

open Quasigroup Quasigroup.Space Twist.Point
open scoped Twist
variable {V : Type} [Quasigroup.Space V] {D : Seed V}
local notation "q" => (List.length (Table.points (V:=V)))
local notation "Site" => Point D
variable {S : SetV (Point D)}

/-- Leave enough room between the independence number of the
base triple system and the pairing bound. -/
def Margin (V : Type) [Quasigroup.Space V] :=
  ∀ T : SetV V, noLine T → 2 * size T + 7 ≤ (Table.points (V:=V)).length

theorem inner_bound (ok : noLine S) (gap : Margin V) :
    2 * size (fun i => S (low D i)) + 5 ≤ q := by
  let T := fun i => S (low D i)
  let A := fun i => T i ∧ i≠D.a
  have ind : noLine A := by
    apply cap_iff.mpr
    intro x y xy hx hy hz
    have clear : flag D x y = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      have eq : block x y = special D := by simpa [flag] using h
      have atA : block x y D.a := by rw [eq]; exact .inl rfl
      rcases atA with e|e|e
      · exact hx.2 e.symm
      · exact hy.2 e.symm
      exact hz.2 e.symm
    apply cap_iff.mp ok (low D x) (low D y) (fun e => xy (Twist.Point.cell.inj e).1) hx.1 hy.1
    unfold low Twist.low
    rw [cross D xy,clear]
    exact hz.1
  have h := gap A ind
  have le : size T ≤ size A + 1 := drop_le T D.a
  change 2 * size T + 5 ≤ q
  omega

theorem outer_bound (ok : noLine S) {u : V} (hu : S (low D u)) :
    2 * size (fun p => S p ∧ rim p) ≤ q+4 := by
  have sub : Twist.Supported (singleMask D) (special D) := fun _ _ _ h => flag_hit D h
  have bound := Twist.outside sub ok (u:=u) hu
  rw [card_special] at bound
  exact bound

theorem no_low (ok : noLine S) (gap : Margin V) (big : q ≤ size S) (u : V) :
    ¬S (low D u) := by
  intro h
  have a := inner_bound ok gap
  have b := outer_bound ok h
  rw [restrict] at big
  omega

theorem subset_rim (ok : noLine S) (gap : Margin V) (big : q ≤ size S) (p : Site)
    (hp : S p) : rim p := by
  cases p with
  | star => trivial
  | cell x b =>
    cases b
    · exact False.elim (no_low ok gap big x hp)
    rfl

theorem maximum_shape (ok : noLine S) (gap : Margin V) (big : q ≤ size S) :
    ∃ i, special D i ∧ S=except D i := by
  have miss : ∃ i, special D i ∧ ¬S (high D i) := by
    apply Classical.byContradiction
    intro no
    have yes (i) (hi : special D i) : S (high D i) :=
      Classical.byContradiction fun h => no ⟨i,hi,h⟩
    exact ok.excludes (tip_line D) (yes _ (.inl rfl)) (yes _ (.inr (.inl rfl)))
      (yes _ (.inr (.inr rfl)))
  obtain ⟨i,sp,absent⟩ := miss
  refine ⟨i,sp,?_⟩
  have sub (p) (hp : S p) : except D i p :=
    ⟨subset_rim ok gap big p hp,fun e => absent (e ▸ hp)⟩
  funext p
  apply propext
  refine ⟨sub p,?_⟩
  intro hp
  apply Classical.byContradiction
  intro h
  have weak := size_mono (S:=S) (T:=fun j => except D i j ∧ j≠p)
    (fun j s => ⟨sub j s,fun e => h (e ▸ s)⟩)
  have one := drop_eq hp
  have exactSize := (high_set sp).2
  omega

theorem independence (D : Seed V) (gap : Margin V) : Independence (Point D) q := by
  have atA : special D D.a := .inl rfl
  refine ⟨⟨_,high_set atA⟩,?_⟩
  intro S ok
  apply Nat.le_of_not_gt
  intro large
  obtain ⟨i,sp,same⟩ := maximum_shape ok gap (Nat.le_of_lt large)
  rw [same,(high_set sp).2] at large
  omega

#print axioms maximum_shape

end Switch

end
end Triples
