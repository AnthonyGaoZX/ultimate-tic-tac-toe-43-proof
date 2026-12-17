import Triples.Switch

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

abbrev rim : SetV Site := Twist.rim
def tip (p : Point D) : Prop := ∃ x, special D x ∧ p=high D x
def regular (p : Point D) : Prop := rim p ∧ ¬tip p


theorem measure (S : SetV Site) :
    size S = bit (S star) + (size (fun i => S (low D i)) + size (fun i => S (high D i))) :=
  Twist.measure _

theorem card_rim (D : Seed V) : size (rim (D:=D)) = q + 1 := Twist.card_rim _

theorem restrict (S : SetV Site) :
    size S = size (fun i => S (low D i)) + size (fun p => S p ∧ rim p) :=
  Twist.restrict _

theorem card_special (D : Seed V) : size (special D) = 3 := by
  have h := Quasigroup.distinct D.ne
  have ex : ¬pair D.a D.b (op D.a D.b) :=
    fun t => t.elim h.2.1.symm h.2.2.symm
  rw [size_eq (S:=special D) (T:=fun i => pair D.a D.b i ∨ i=op D.a D.b)
     (by simp [special,block,trio,pair,or_assoc])]
  rw [insert_eq ex,num_pair D.ne]

theorem tip_high (D : Seed V) (i : V) : tip (high D i) ↔ special D i := by
  simp [tip,high,Twist.high]

theorem card_tip (D : Seed V) : size (tip (D:=D)) = 3 := by
  rw [measure]
  have none : size (fun i => tip (low D i)) = 0 := size_zero (by simp [low,tip,high,Twist.high,Twist.low])
  have star_ne : ¬tip (star : Point D) := by simp [tip,high,Twist.high]
  rw [none,bit_false star_ne,size_eq (tip_high D),card_special]

theorem card_regular (D : Seed V) : size (regular (D:=D)) = q-2 := by
  have part := partition (rim (D:=D)) tip
  have sub : size (fun p : Point D => rim p ∧ tip p) = size (tip (D:=D)) := by
    apply size_eq
    intro p
    refine ⟨And.right,fun h => ⟨?_,h⟩⟩
    obtain ⟨i,_,rfl⟩ := h
    rfl
  rw [sub,card_tip,card_rim] at part
  unfold regular
  omega

/-- The only triple wholly on the rim is the switched triple. -/
theorem tip_line (D : Seed V) : through (high D D.a) (high D D.b) (high D (op D.a D.b)) := by
  apply through_iff.mpr
  have f : flag D D.a D.b = true := by simp [flag,special]
  refine ⟨fun e => D.ne (Twist.Point.cell.inj e).1,?_⟩
  unfold high Twist.high
  rw [cross D D.ne,f]
  rfl

theorem in_rim {p r : Point D} (ne : p≠r)
    (hp : rim p) (hr : rim r) (ht : rim (op p r)) :
    ∀ i, special D i → high D i=p ∨ high D i=r ∨ high D i=op p r := by
  cases p with
  | star =>
    cases r with
    | star => contradiction
    | cell y b =>
      change b=true at hr
      subst b
      exact False.elim (Bool.noConfusion ht)
  | cell x s =>
    change s=true at hp
    subst s
    cases r with
    | star => exact False.elim (Bool.noConfusion ht)
    | cell y t =>
      change t=true at hr
      subst t
      have xy : x≠y := fun e => ne (by rw [e])
      rw [cross D xy] at ht ⊢
      have f : flag D x y = true := by
        change Twist.parity true true (flag D x y)=true at ht
        cases e : flag D x y <;> simp [Twist.parity,e] at ht ⊢
      rw [f]
      have eq : block x y=special D := by simpa [flag] using f
      rw [←eq]
      intro i hi
      rcases hi with rfl|rfl|rfl
      · exact .inl rfl
      · exact .inr (.inl rfl)
      exact .inr (.inr rfl)

def except (D : Seed V) (i : V) : SetV (Point D) := fun p => rim p ∧ p≠high D i

theorem high_set {i : V} (sp : special D i) :
    noLine (except D i) ∧ size (except D i)=q := by
  constructor
  · apply cap_iff.mpr
    intro p r ne hp hr ht
    rcases in_rim ne hp.1 hr.1 ht.1 i sp with e|e|e
    · exact hp.2 e.symm
    · exact hr.2 e.symm
    exact ht.2 e.symm
  have minus := drop_eq (S:=rim (D:=D)) (p:=high D i) rfl
  rw [card_rim] at minus
  exact Nat.add_right_cancel minus

end Switch

end
end Triples
