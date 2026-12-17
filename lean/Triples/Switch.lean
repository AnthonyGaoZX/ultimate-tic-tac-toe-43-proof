import Triples.Sides

namespace Triples
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000

namespace Switch

open Quasigroup Quasigroup.Space
variable {V : Type} [Quasigroup.Space V]

/- A twofold construction with one exceptional base line. Each
fibre has two points numbered 0 and 1. The third point of a
same-fibre pair is the extra point star. Elsewhere the three
bits sum to zero, except on the distinguished line. -/
structure Seed (V : Type) [Quasigroup.Space V] where
  a : V
  b : V
  ne : a ≠ b

variable (D : Seed V)

def special := block D.a D.b
def flag (x y : V) : Bool := if block x y = special D then true else false

theorem sym_flag (x y : V) : flag D x y = flag D y x := by
  have eq : block x y = block y x := by
    funext u
    apply propext
    simp only [block,trio,comm y x]
    grind
  rw [flag,flag,eq]

theorem inv_flag {x y : V} (h : x≠y) : flag D x (op x y) = flag D x y := by
  have eq : block x y = block x (op x y) :=
    reorder (Quasigroup.distinct h).2.1 (.inl rfl) (.inr (.inr rfl))
  unfold flag
  rw [←eq]

theorem flag_hit {x y : V} (flagged : flag D x y = true) :
    special D x ∧ special D y ∧ special D (op x y) := by
  have eq : block x y=special D := by simpa [flag] using flagged
  rw [← eq]
  exact ⟨.inl rfl,.inr (.inl rfl),.inr (.inr rfl)⟩


open scoped Twist
open Twist.Point
def singleMask : Twist.Mask V := ⟨flag D,sym_flag D,inv_flag D⟩
abbrev Point := Twist.Point (singleMask D)
abbrev high := Twist.high (singleMask D)
abbrev low := Twist.low (singleMask D)

theorem count : (Table.points (V:=Point D)).length =
    2*(Table.points (V:=V)).length+1 := Twist.count _

theorem cross {x y : V} (ne : x≠y) (s t : Bool) :
    op (cell x s : Point D) (cell y t) =
      cell (op x y) (Twist.parity s t (flag D x y)) :=
  Twist.cross _ ne s t

end Switch

end
end Triples
