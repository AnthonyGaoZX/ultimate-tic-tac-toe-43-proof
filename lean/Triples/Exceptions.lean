import Triples.Mixed
import Triples.PlaneBound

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

theorem separation {x p r : Site} {i : V} (sp : special D i)
    (line : through x p r) (away : ¬except D i x) (leave : ¬except D i p)
    (take : except D i r) : SplitsAt x q := by
  have hi := high_set sp
  refine ⟨p,r,line,except D i,?_,take,Nat.le_of_eq hi.2.symm,hi.1⟩
  exact fun j hj => ⟨fun e => away (e ▸ hj),fun e => leave (e ▸ hj)⟩

theorem top_splits {x : V} (sp : special D x) : SplitsAt (high D x) q := by
  have line : through (high D x) (low D x) star := by
    rw [through_iff]
    change high D x ≠ low D x ∧ Twist.complete (singleMask D) _ _ = star
    simp [high,low,Twist.high,Twist.low,Twist.complete]
  apply separation sp line <;> simp [except,rim,high,low,Twist.high,Twist.low,Twist.rim]

theorem bottom_splits (D : Seed V) (x : V) : SplitsAt (low D x) q := by
  by_cases sp : special D x
  · have line : through (low D x) (high D x) star := by
      rw [through_iff]
      change low D x ≠ high D x ∧ Twist.complete (singleMask D) _ _ = star
      simp [high,low,Twist.high,Twist.low,Twist.complete]
    apply separation sp line <;> simp [except,rim,high,low,Twist.high,Twist.low,Twist.rim]
  have ne : x≠D.a := fun e => sp (.inl e)
  have flag0 : flag D x D.a=false :=
    Bool.eq_false_iff.mpr fun h => sp (flag_hit D h).1
  have same : through (low D x) (high D D.a) (high D (op x D.a)) := by
    apply through_iff.mpr
    refine ⟨fun e => ne (Twist.Point.cell.inj e).1,?_⟩
    unfold low high Twist.low Twist.high
    rw [cross D ne,flag0]
    rfl
  apply separation (show special D D.a from .inl rfl) same
  · simp [except,rim,low,Twist.low,Twist.rim]
  · simp [except]
  exact ⟨rfl,fun e => (Quasigroup.distinct ne).2.2 (Twist.Point.cell.inj e).1.symm⟩

theorem splits (gap : Margin V) (x : Site) : SplitsAt x q ↔ ¬regular x := by
  constructor
  · rintro ⟨p,r,_,T,sub,_,big,ok⟩ ⟨outer,no⟩
    obtain ⟨i,sp,rfl⟩ := maximum_shape ok gap big
    have keep : except D i x := ⟨outer,fun e => no ⟨i,sp,e⟩⟩
    exact (sub x keep).1 rfl
  intro notreg
  cases x with
  | star => exact False.elim (notreg ⟨trivial,by simp [tip,high,Twist.high]⟩)
  | cell i t =>
    cases t
    · exact bottom_splits D i
    have sp : special D i := by
      apply Classical.byContradiction
      intro no
      exact notreg ⟨rfl,fun h => no ((tip_high D i).mp h)⟩
    exact top_splits sp

theorem local_time (gap : Margin V) (x : Site) (t : Nat) :
    first t (x,x) ↔ (if regular x then 10*q-1 else 10*q+1) ≤ t := by
  have I := independence D gap
  have big := Table.order (V:=V)
  have bound := count D
  rw [Table.order] at bound
  rw [fixed_double I (I.uncovered (by omega)) (sts x),deadline,count,localIndex,splits gap]
  by_cases reg : regular x
  · simp only [reg,not_true,↓reduceIte]
    omega
  simp only [reg,not_false_eq_true,↓reduceIte]
  omega

theorem switched (D : Seed V) (gap : Margin V) :
    Exact (Point D) (10*q-1) ∧
    (∀ x y : Point D, first (10*q-1) (x,y) ↔ x=y ∧ regular x) ∧
    size (regular (D:=D)) = q-2 := by
  have I := independence D gap
  have big := Table.order (V:=V)
  have bound := count D
  rw [Table.order] at bound
  have common : regular (star : Point D) := ⟨trivial,by simp [tip,high,Twist.high]⟩
  have stop : ¬ SplitsAt (star : Point D) (q-1+1) := by
    rw [show q-1+1=q by omega,splits gap]
    exact fun h => h common
  have attack := split_upper (sts _) stop
  have limit : q-1 ≤ (Table.points (V:=Point D)).length-3 := by rw [count]; omega
  have both := criterion attack (split_lower (I.uncovered (by omega)) I.almost) limit
  have time : deadline (Point D) (q-1) = 10*q-1 := by rw [deadline,count]; omega
  rw [time] at both
  refine ⟨both.1,?_,card_regular D⟩
  intro x y
  constructor
  · intro ok
    have eq : x=y := (both.2.2 (x,y) ok).1
    subst y
    rw [local_time gap] at ok
    exact ⟨rfl,Classical.byContradiction fun bad => by rw [ite_eq_right bad] at ok; omega⟩
  rintro ⟨rfl,reg⟩
  rw [local_time gap,ite_eq_left reg]
  exact Nat.le_refl _

#print axioms local_time
#print axioms switched

open scoped Ternary

def exampleSeed (k : Nat) : Seed (Ternary.Point (k+1)) :=
  ⟨fun _ => 0, fun _ => 1, by
    intro same
    have bad : (0 : Fin 3)=1 := congrFun same 0
    exact (by decide : (0 : Fin 3)≠1) bad⟩

abbrev Example (k : Nat) := Point (exampleSeed k)

theorem base_gap (k : Nat) : Margin (Ternary.Point (k+1)) := by
  intro T ok
  rw [Ternary.count]
  exact Ternary.margin k T ok

/-- A family of complete Steiner triple systems with a different
deadline at some universal doubles. In order 2v+1, precisely v-2
of the doubles achieve 10v-1. All other doubles need 10v+1. -/
theorem family (k : Nat) :
    Steiner (Example k) ∧ (Table.points (V:=Example k)).length = 2*3^(k+3)+1 ∧
    Exact (Example k) (10*3^(k+3)-1) ∧
    (∀ x y : Example k, first (10*3^(k+3)-1) (x,y) ↔ x=y ∧ regular x) ∧
    size (regular (D:=exampleSeed k)) = 3^(k+3)-2 ∧
    (∀ (x : Example k) (t : Nat), first t (x,x) ↔
      (if regular x then 10*3^(k+3)-1 else 10*3^(k+3)+1) ≤ t) := by
  have n : (Table.points (V:=Ternary.Point (k+1))).length = 3^(k+3) := Ternary.count _
  have tab := count (exampleSeed k)
  have result := switched (exampleSeed k) (base_gap k)
  rw [n] at result tab
  refine ⟨sts,tab,result.1,result.2.1,result.2.2,?_⟩
  intro x t
  have loc := local_time (base_gap k) x t
  rw [n] at loc
  exact loc

#print axioms family

end Switch

end
end Triples
