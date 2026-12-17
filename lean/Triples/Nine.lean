import Triples.Criterion
namespace Triples
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000

namespace Nine
abbrev Point := Fin 9
abbrev rules : List (Triple Point) := [(0,1,2),(3,4,5),(6,7,8),(0,3,6),
  (1,4,7),(2,5,8),(0,4,8),(2,4,6)]

local instance table : Table Point where
  points := [0,1,2,3,4,5,6,7,8]
  nodup := by decide
  mem := by decide
  extra := 2
  order := rfl
  lines := rules
  three := by unfold different; decide
  unique := by unfold touches; decide +kernel

theorem centre : ∀ a : Point, Universal a → a=4 := by
  have away : ∀ a : Point, a≠4 → ∃ b : Point, a≠b ∧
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

theorem threat : AttackPoint (4 : Point) 5 := by
  have all : ∀ b : Point, 4≠b →
      through 4 b (opposite b) ∧ ∀ j : Point, j≠opposite b →
        ∃ l ∈ rules, ¬touches l 4 ∧ ¬touches l b ∧ ¬touches l j := by
    unfold through touches
    decide +kernel
  intro b ne
  obtain ⟨ln,go⟩ := all b ne
  refine ⟨opposite b,ln,?_⟩
  intro S sub seen ok
  apply Nat.le_of_not_gt
  intro big
  let rest := fun i => others 4 b i ∧ ¬S i
  have atMost : size rest ≤ 1 := by
    have num : size (others 4 b) = 7 := num_others ne
    have part := partition (others 4 b) S
    rw [size_eq (T:=S) (fun i => and_iff_right_of_imp (sub i))] at part
    unfold rest
    omega
  obtain ⟨j,ne',one⟩ : ∃ j : Point, j≠opposite b ∧ ∀ i, rest i → i=j := by
    by_cases any : ∃ x, rest x
    · obtain ⟨j,hj⟩ := any
      exact ⟨j,fun eq => hj.2 (eq.symm ▸ seen),fun i hi => small_iff.mp atMost i j hi hj⟩
    exact ⟨4,Ne.symm ln.2.1,fun i hi => (any ⟨i,hi⟩).elim⟩
  obtain ⟨l,hl,x,y,z⟩ := go _ ne'
  apply ok l hl
  intro i hi
  apply Classical.byContradiction
  intro no
  have r : rest i := ⟨⟨fun e => x (e ▸ hi),fun e => y (e ▸ hi)⟩,no⟩
  exact z (one i r ▸ hi)

theorem defence : Defenders Point 5 := by
  intro a full
  obtain rfl : a=4 := centre a full
  have ne : (4 : Point) ≠ 0 := by decide
  refine ⟨0,ne,?_,?_⟩
  · refine ⟨(2,5,8),by decide,?_⟩
    unfold touches others
    decide
  let Z := others (4 : Point) 0
  let W := fun x => Z x ∧ x≠2
  refine ⟨8,?_,fun x => W x ∧ x≠6,fun _ hx => hx.1.1,?_,?_,?_⟩
  · unfold through touches
    decide
  · simp [W,Z,others]
  · have num : size Z = 7 := num_others ne
    have p : size Z ≤ size W + 1 := drop_le Z 2
    have q := drop_le W 6
    omega
  unfold noLine W Z others touches
  decide +kernel

/-- Row-major numbering, starting at zero. Only the double centre attains 43. -/
theorem nine : Exact Point 43 ∧ ∀ m : Point × Point, first 43 m ↔ m=(4,4) := by
  have result := criterion threat defence (by decide)
  refine ⟨result.1,?_⟩
  rintro ⟨a,b⟩
  constructor
  · intro good
    obtain ⟨eq,full⟩ := result.2.2 (a,b) good
    have x : a=4 := centre a full
    have y : b=4 := Eq.trans eq.symm x
    rw [x,y]
  intro eq
  rw [eq]
  exact result.2.1

/-- Every other opening fails even with another two plies. -/
theorem by45 : ∀ m : Point × Point, first 45 m ↔ m=(4,4) := by
  rintro ⟨x,y⟩
  constructor
  · intro play
    have complete := universal_of_attack threat
    obtain ⟨eq,full⟩ := only_doubles complete (by decide : 6 ≤ Table.extra Point + 4)
      (x,y) play
    have a : x=4 := centre _ full
    have b : y=4 := Eq.trans eq.symm a
    rw [a,b]
  intro eq
  have go := (nine.2 _).mpr eq
  unfold first at *
  exact go.more (by decide)

#print axioms nine
#print axioms by45

end Nine

end
end Triples
