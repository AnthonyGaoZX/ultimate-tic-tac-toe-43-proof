import Triples.Split
namespace Triples
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000

namespace Uneven
abbrev Point := Fin 9
abbrev rules : List (Triple Point) := [(0,1,2),(0,3,4),(0,5,6),(0,7,8),
  (1,3,5),(1,4,6),(2,3,7),(2,6,8)]

local instance table : Table Point where
  points := [0,1,2,3,4,5,6,7,8]
  nodup := by decide
  mem := by decide
  extra := 2
  order := rfl
  lines := rules
  three := by unfold different; decide
  unique := by unfold touches; decide +kernel

theorem apex : ∀ a : Point, Universal a → a=0 := by
  have away : ∀ a : Point, a≠0 → ∃ b : Point, a≠b ∧
      ∀ l ∈ rules, ¬(touches l a ∧ touches l b) := by
    unfold touches
    decide +kernel
  intro a full
  apply Classical.byContradiction
  intro na
  obtain ⟨b,ab,ok⟩ := away a na
  obtain ⟨d,_,_,_,l,hl,la,lb,_⟩ := full b ab
  exact ok l hl ⟨la,lb⟩

def opposite (b : Point) : Point := ⟨8-b.val,by omega⟩

theorem openLines : Uncovered Point := by
  unfold Uncovered HitLine others touches
  decide +kernel

theorem threat : AttackPoint (0 : Point) 6 := by
  have full : Universal (0 : Point) := by
    unfold Universal through touches
    decide +kernel
  intro b ne
  obtain ⟨d,ln⟩ := full _ ne
  refine ⟨d,ln,?_⟩
  intro T sub td ok
  exact Rooted.bound (h:=size T) ⟨d,ln,T,sub,td,Nat.le_refl _,ok⟩ (openLines _ _ ne)

theorem defence : Defenders Point 6 := by
  intro a full
  obtain rfl : a=0 := apex a full
  have ne : (0 : Point)≠3 := by decide
  refine ⟨3,ne,openLines _ _ ne,4,?_,fun x => others 0 3 x ∧ x≠6,
    fun _ hx => hx.1,?_,?_,?_⟩
  · unfold through touches
    decide
  · unfold others
    decide
  · have width : size (others (0 : Point) 3) = 7 := num_others ne
    have := drop_le (others (0 : Point) 3) 6
    omega
  unfold noLine others touches
  decide +kernel

theorem uneven : Exact Point 45 ∧ ∀ m : Point × Point, first 45 m ↔ m=(0,0) := by
  have result := criterion threat defence (by decide)
  refine ⟨result.1,?_⟩
  rintro ⟨a,b⟩
  constructor
  · intro good
    obtain ⟨eq,full⟩ := result.2.2 (a,b) good
    have x : a=0 := apex a full
    have y : b=0 := Eq.trans eq.symm x
    rw [x,y]
  intro eq
  rw [eq]
  exact result.2.1

#print axioms uneven
end Uneven

end
end Triples
