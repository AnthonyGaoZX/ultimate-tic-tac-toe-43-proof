import Triples.Quasigroup

namespace Triples
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000

namespace Twist

open Quasigroup Quasigroup.Space
variable {V : Type} [Quasigroup.Space V]

/-- A bit attached to each unordered line of the base system. -/
structure Mask (V : Type) [Quasigroup.Space V] where
  flag : V → V → Bool
  sym_flag : ∀ x y, flag x y = flag y x
  inv_flag : ∀ {x y}, x≠y → flag x (op x y) = flag x y

open Mask
inductive Point (D : Mask V) where
  | star
  | cell (i : V) (t : Bool)

open Point
variable (D : Mask V)

def low (x : V) : Point D := cell x false
def high (x : V) : Point D := cell x true
def parity (s t e : Bool) := Bool.xor (Bool.xor s t) e

def complete : Point D → Point D → Point D
  | star, star => star
  | star, cell x t => cell x (!t)
  | cell x t, star => cell x (!t)
  | cell x s, cell y t => if x=y then (if s=t then cell x s else star)
       else cell (op x y) (parity s t (flag D x y))

theorem idemp (i : Point D) : complete D i i=i := by
  cases i <;> simp [complete]

theorem commute (i j : Point D) : complete D i j = complete D j i := by
  cases i <;> cases j <;> try rfl
  rename_i x s y t
  by_cases h : x=y
  · subst y
    cases s <;> cases t <;> simp [complete]
  have eq : ∀ a b c, parity a b c=parity b a c := by decide
  rw [complete,complete,ite_eq_right h,ite_eq_right (Ne.symm h),
    comm x y,sym_flag D x y,eq s t]

theorem inverse (i j : Point D) : complete D i (complete D i j)=j := by
  cases i with
  | star => cases j <;> simp [complete]
  | cell x s =>
    cases j with
    | star => cases s <;> simp [complete]
    | cell y t =>
      by_cases h : x=y
      · subst y
        cases s <;> cases t <;> simp [complete]
      have eq : ∀ a b c, parity a (parity a b c) c=b := by decide
      simp only [complete,h,(Quasigroup.distinct h).2.1,↓reduceIte,inv_flag D h,inv,eq]

def listing : List (Point D) :=
  star :: ((points (V:=V)).map (low D) ++ (points (V:=V)).map (high D))

theorem listed (p : Point D) : p ∈ listing D := by
  cases p with
  | star => simp [listing]
  | cell x b =>
    cases b <;> simp [listing,low,high,mem x]

theorem distinct_listing : (listing D).Nodup := by
  rw [listing,List.nodup_cons,List.Nodup,List.pairwise_append]
  refine ⟨by simp [low,high],?_,?_,?_⟩
  · exact List.pairwise_map.mpr (List.Pairwise.imp
      (fun a h => a (Point.cell.inj h).1) nodup)
  · exact List.pairwise_map.mpr (List.Pairwise.imp
      (fun a h => a (Point.cell.inj h).1) nodup)
  intro x hx y hy eq
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
  exact Bool.noConfusion (Point.cell.inj eq).2

theorem list_length : (listing D).length = 2*(points (V:=V)).length+1 := by
  simp [listing,Nat.two_mul]

scoped instance space : Quasigroup.Space (Point D) where
  points := listing D
  nodup := distinct_listing D
  mem := listed D
  order := by rw [list_length]; have := order (V:=V); omega
  op := complete D
  idem := idemp D
  comm := commute D
  inv := inverse D

theorem count : (Table.points (V:=Point D)).length =
    2*(Table.points (V:=V)).length+1 := list_length D

theorem cross {x y : V} (ne : x≠y) (s t : Bool) :
    op (cell x s : Point D) (cell y t) =
      cell (op x y) (parity s t (flag D x y)) := by
  change complete _ _ _ = _
  rw [complete,ite_eq_right ne]

end Twist

end
end Triples
