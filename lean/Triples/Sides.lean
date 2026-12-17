import Triples.Twist

namespace Triples
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000

namespace Twist

open Quasigroup Quasigroup.Space Point Mask
variable {V : Type} [Quasigroup.Space V] {D : Mask V}
local notation "q" => (List.length (Table.points (V:=V)))
local notation "Site" => Point D
variable {S : SetV (Point D)}
def rim : Point D → Prop
  | star => True
  | cell _ t => t = true

theorem measure (S : SetV Site) :
    size S = bit (S star) + (size (fun i => S (low D i)) + size (fun i => S (high D i))) := by
  change ((listing D).map (fun x => bit (S x))).sum = _
  rw [listing,List.map_cons,List.map_append,List.sum_cons,List.sum_append,
    List.map_map,List.map_map]
  rfl

theorem card_rim (D : Mask V) : size (rim (D:=D)) = q + 1 := by
  rw [measure]
  have none : size (fun i => rim (low D i)) = 0 := size_zero (by simp [low,rim])
  have all : size (fun i => rim (high D i)) = q := by
    rw [size_eq (T:=fun _ => True) (by simp [high,rim]),size_all,Table.order]
  rw [none,all,bit_true (show rim (star : Point D) from trivial)]
  omega

theorem restrict (S : SetV Site) :
    size S = size (fun i => S (low D i)) + size (fun p => S p ∧ rim p) := by
  rw [measure,measure (fun p : Point D => S p ∧ rim p)]
  simp only [high,low,rim,and_true,Bool.false_eq_true,and_false,size_none]
  omega


def SetCover (D : Mask V) (C : SetV V) :=
  ∀ x y, x≠y → D.flag x y=true → C x ∨ C y ∨ C (op x y)

def Least (D : Mask V) (t : Nat) :=
  (∃ C, SetCover D C ∧ size C=t) ∧ ∀ C, SetCover D C → t ≤ size C

def absent (S : SetV Site) : SetV V := fun x => ¬S (high D x)

def retain (D : Mask V) (C : SetV V) : SetV (Point D)
  | star => True
  | cell x b => b=true ∧ ¬C x

theorem side_count (D : Mask V) (C : SetV V) : size (retain D C) + size C = q+1 := by
  rw [measure]
  have none : size (fun i => retain D C (low D i)) = 0 :=
    size_zero (by simp [low,retain])
  have eq : size (fun i => retain D C (high D i)) = size (fun i => ¬C i) :=
    size_eq (by simp [high,retain])
  have n := Table.order (V:=V)
  have h := complement C
  rw [none,eq,bit_true (show retain D C star from trivial)]
  omega

theorem omissions (ok : noLine S) : SetCover D (absent S) := by
  intro x y ne h
  apply Classical.byContradiction
  intro clear
  simp only [absent,not_or,Classical.not_not] at clear
  apply cap_iff.mp ok (high D x) (high D y) (fun eq => ne (Point.cell.inj eq).1)
    clear.1 clear.2.1
  rw [high,high,cross D ne,h]
  exact clear.2.2

theorem keep {C : SetV V} (good : SetCover D C) : noLine (retain D C) := by
  apply cap_iff.mpr
  intro p r ne hp hr ht
  cases p with
  | star =>
    cases r with
    | star => contradiction
    | cell y b =>
      cases b
      · exact Bool.noConfusion hr.1
      exact Bool.noConfusion ht.1
  | cell x s =>
    cases s
    · exact Bool.noConfusion hp.1
    cases r with
    | star => exact Bool.noConfusion ht.1
    | cell y t =>
      cases t
      · exact Bool.noConfusion hr.1
      have xy : x≠y := fun e => ne (by rw [e])
      rw [cross D xy] at ht
      have f : D.flag x y = true := by
        have e : parity true true (D.flag x y)=true := ht.1
        cases h : D.flag x y <;> simp [parity,h] at e ⊢
      exact ht.2 (((good x y xy f).resolve_left hp.2).resolve_left hr.2)

theorem side_sub (all : ∀ u, ¬S (low D u)) :
    ∀ p, S p → retain D (absent S) p := by
  intro p hp
  cases p with
  | star => trivial
  | cell x s =>
    cases s
    · exact False.elim (all _ hp)
    exact ⟨rfl,fun h => h hp⟩

end Twist

end
end Triples
