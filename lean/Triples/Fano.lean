import Triples.Design

namespace Triples
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000

namespace Fano
/- Point i represents the nonzero binary vector encoded by i+1. -/
abbrev Point := Fin 7
abbrev rules : List (Triple Point) :=
  [(0,1,2),(0,3,4),(0,5,6),(1,3,5),
   (1,4,6),(2,3,6),(2,4,5)]

local instance table : Table Point where
  points := [0,1,2,3,4,5,6]
  nodup := by decide
  mem := by decide
  extra := 0
  order := rfl
  lines := rules
  three := by unfold different; decide
  unique := by unfold touches; decide +kernel

theorem complete : Steiner Point := by
  unfold Steiner Universal through touches
  decide +kernel

theorem attacks (a : Point) : AttackPoint a 3 := by
  intro b ne
  obtain ⟨d,ln⟩ := complete a b ne
  refine ⟨d,ln,?_⟩
  intro S sub sd ok
  have bound : 2*size S ≤ 6 := pairing_off complete ln sub sd ok
  omega

/- Each row gives b, the third point d and the further omissions
from the independent set, for a in increasing order. -/
def row : Point → Point × Point × Point × Point
  | 0 => (1,2,3,4)
  | 1 => (2,0,3,5)
  | 2 => (3,6,0,1)
  | 3 => (4,0,1,5)
  | 4 => (5,2,0,3)
  | 5 => (6,0,1,3)
  | 6 => (0,5,1,2)

theorem defence : Defenders Point 3 := by
  have line : Uncovered Point := by
    unfold Uncovered HitLine others touches
    decide +kernel
  have witnesses : ∀ a : Point,
      let (b,d,x,y) := row a
      through a b d ∧ d≠x ∧ d≠y ∧
      (∀ l ∈ rules, touches l a ∨ touches l b ∨ touches l x ∨ touches l y) := by
    unfold through touches
    decide +kernel
  intro a _
  have list := witnesses a
  obtain ⟨b,d,x,y,eq⟩ : ∃ b d x y : Point, row a = (b,d,x,y) :=
    by obtain ⟨b,d,x,y⟩ := row a; exact ⟨_,_,_,_,rfl⟩
  rw [eq] at list
  obtain ⟨ln,nx,ny,hit⟩ := list
  let T := others a b
  let U := fun j => T j ∧ j≠x
  let W := fun j => U j ∧ j≠y
  refine ⟨b,ln.1,line a b ln.1,d,ln,W,fun _ t => t.1.1,
    ⟨⟨⟨ln.2.1,ln.2.2.1⟩,nx⟩,ny⟩,?_,?_⟩
  · have width : size T = 5 := num_others ln.1
    have q : size T ≤ size U + 1 := drop_le T x
    have p : size U ≤ size W + 1 := drop_le U y
    omega
  intro l hl all
  rcases hit _ hl with h|h|h|h
  · exact (all _ h).1.1.1 rfl
  · exact (all _ h).1.1.2 rfl
  · exact (all _ h).1.2 rfl
  exact (all _ h).2 rfl

theorem fano : Exact Point 31 ∧ ∀ m : Point × Point, first 31 m ↔ m.1=m.2 := by
  have result := criterion (attacks 0) defence (by decide)
  refine ⟨result.1,?_⟩
  rintro ⟨x,y⟩
  constructor
  · intro ok
    exact (result.2.2 (x,y) ok).1
  intro eq
  change x=y at eq
  subst y
  exact attains (attacks x) (by decide)

#print axioms fano
end Fano

end
end Triples
