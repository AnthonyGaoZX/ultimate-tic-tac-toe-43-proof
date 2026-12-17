import Triples.Sides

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

/-- All lines of parity one are contained in U. -/
def Supported (D : Mask V) (U : SetV V) :=
   ∀ x y, x≠y → D.flag x y = true → U x ∧ U y ∧ U (op x y)

def Sparse (V : Type) [Quasigroup.Space V] :=
   ∀ T : SetV V, noLine T → 3 * size T ≤ (Table.points (V:=V)).length + 3

def marked (D : Mask V) (U : SetV V) : SetV (Point D)
  | star => False
  | cell x b => b=true ∧ U x

variable {U : SetV V}

theorem marked_size (D : Mask V) (U : SetV V) : size (marked D U) = size U := by
  rw [measure]
  have none : size (fun i => marked D U (low D i)) = 0 :=
    size_zero (by simp [low,marked])
  have eq : size (fun i => marked D U (high D i)) = size U :=
    size_eq (by simp [high,marked])
  rw [none,eq,bit_false (show ¬marked D U star from id),Nat.zero_add,Nat.zero_add]

theorem inside (ok : noLine S) (sp : Sparse V) (part : Supported D U) :
    3 * size (fun i => S (low D i)) ≤ q + 3 + 3 * size U := by
  let T := fun i => S (low D i)
  let A := fun i => T i ∧ ¬ U i
  have ind : noLine A := by
    apply cap_iff.mpr
    intro x y xy hx hy hz
    have clear : D.flag x y = false :=
      Bool.eq_false_iff.mpr (fun e => hx.2 (part x y xy e).1)
    apply cap_iff.mp ok (low D x) (low D y) (fun e => xy (Point.cell.inj e).1) hx.1 hy.1
    unfold low
    rw [cross D xy,clear]
    exact hz.1
  have h := sp A ind
  have le : size T ≤ size A + size U := diff_bound T U
  change 3 * size T ≤ q + 3 + 3 * size U
  omega

theorem send_rim (part : Supported D U) (u : V) (p : Site) (out : rim p) (free : ¬marked D U p) :
    rim (op (low D u) p) := by
  cases p with
  | star => rfl
  | cell x s =>
    change s=true at out
    subst s
    by_cases eq : u=x
    · subst x
      change rim (complete D (cell u false) (cell u true))
      simp [complete,rim]
    have flag0 : D.flag u x=false := by
      apply Bool.eq_false_iff.mpr
      intro h
      exact free ⟨rfl,(part _ _ eq h).2.1⟩
    rw [low,cross D eq,flag0]
    rfl

theorem outside (part : Supported D U) (ok : noLine S) {u : V} (hu : S (low D u)) :
    2 * size (fun p => S p ∧ rim p) ≤ q+1+size U := by
  let A := fun p => S p ∧ rim p
  let B := fun p : Site => rim p ∧ ¬S p
  let C := fun p => A p ∧ ¬marked D U p
  have image (p) (hp : C p) : B (op (low D u) p) := by
    have ne : low D u≠p := by
      intro eq
      have bad := hp.1.2
      rw [←eq] at bad
      exact Bool.noConfusion bad
    exact ⟨send_rim part u p hp.1.2 hp.2,cap_iff.mp ok _ _ ne hu hp.1.1⟩
  have inj : size C ≤ size B := inject_size _ image (fun _ _ _ _ e => left_cancel e)
  have gap : size A ≤ size C + size (marked D U) := diff_bound A _
  rw [marked_size] at gap
  have sum : size A + size B = q+1 := by
    rw [show size A=size (fun p => rim p ∧ S p) from size_eq (fun _ => and_comm),
      ← card_rim D]
    exact partition _ _
  change 2 * size A ≤ q+1+size U
  omega


theorem no_low (ok : noLine S) (sp : Sparse V) (part : Supported D U)
    (room : 15 * size U + 3 < q) (big : q+1-size U ≤ size S) (i : V) :
    ¬ S (low D i) := by
  intro h
  have := inside ok sp part
  have := outside part ok h
  rw [restrict] at big
  omega

theorem covered (part : Supported D U) : SetCover D U :=
  fun x y xy h => .inl (part x y xy h).1

variable {t : Nat}

theorem large_form (ok : noLine S) (sp : Sparse V) (part : Supported D U)
    (room : 15 * size U + 3 < q) (min : Least D t)
    (big : q+1-t ≤ size S) :
    SetCover D (absent S) ∧ size (absent S) = t ∧ S = retain D (absent S) := by
  have cover := omissions ok
  have k := min.2 _ cover
  have bound := min.2 _ (covered part)
  have sub := side_sub (no_low ok sp part room (by omega))
  have le := size_mono sub
  have card := side_count D (absent S)
  refine ⟨cover,by omega,?_⟩
  funext p
  apply propext
  refine ⟨sub p,?_⟩
  intro hp
  apply Classical.byContradiction
  intro bad
  have small := size_mono (S:=S) (T:=fun j => retain D (absent S) j ∧ j≠p)
    (fun j hj => ⟨sub j hj,fun e => bad (e ▸ hj)⟩)
  have one := drop_eq hp
  omega

theorem number (sp : Sparse V) (part : Supported D U)
    (room : 15 * size U + 3 < q) (min : Least D t) :
    Independence (Point D) (q+1-t) := by
  obtain ⟨C,hc,n⟩ := min.1
  have eq := side_count D C
  refine ⟨⟨_,keep hc,by omega⟩,?_⟩
  intro S ok
  apply Nat.le_of_not_gt
  intro large
  obtain ⟨_,card,e⟩ := large_form ok sp part room min (Nat.le_of_lt large)
  have len := side_count D (absent S)
  have same := congrArg size e
  omega

#print axioms number

/-- A small set of exceptional lines on a large base transfers
minimum transversal size to a complete Steiner game. -/
theorem reduction (sp : Sparse V) (part : Supported D U)
    (room : 15 * size U + 3 < q) (min : Least D t) :
    Independence (Point D) (q+1-t) ∧
    Exact (Point D) (10*q+1-2*t) ∧
    first (10*q+1-2*t) ((star : Point D),star) := by
  have I := number sp part room min
  have base := Table.order (V:=V)
  have n := count D
  rw [Table.order] at n
  have width := min.2 _ (covered part)
  have stop : ¬SplitsAt (star : Point D) (q+1-t-1+1) := by
    rintro ⟨p,r,_,T,sub,_,big,ok⟩
    obtain ⟨_,_,same⟩ := large_form ok sp part room min (by omega)
    have mem : T star := by rw [same]; trivial
    exact (sub _ mem).1 rfl
  have limit : q+1-t-1 ≤ (Table.points (V:=Point D)).length-3 := by rw [count]; omega
  have h := criterion (split_upper (sts _) stop)
    (split_lower (I.uncovered (by omega)) I.almost) limit
  have time : deadline (Point D) (q+1-t-1) = 10*q+1-2*t := by
    rw [deadline,count]
    omega
  rw [time] at h
  exact ⟨I,h.1,h.2.1⟩

#print axioms reduction

end Twist

end
end Triples
