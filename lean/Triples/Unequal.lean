import Triples.Range

namespace Triples
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000

namespace Unequal

/- 0,...,4 represent a₀,...,a₄. The other eight points are the
binary triples, numbered by adding five to the binary value. -/
abbrev Point := Fin 13
abbrev rules : List (Triple Point) :=
  [(0,1,2),(0,3,4),(1,3,5),(1,4,8),
   (0,5,6),(0,7,8),(0,9,10),(0,11,12),
   (1,6,7),(1,9,12),(1,10,11),(2,5,7),
   (2,6,8),(2,9,11),(2,10,12),(3,6,10),
   (3,7,11),(3,8,12),(4,5,10),(4,6,9),
   (4,7,12)]

theorem compare_lines : ∀ l ∈ rules, ∀ r ∈ rules, l = r ∨
    ((touches r l.1 → ¬touches r l.2.1 ∧ ¬touches r l.2.2) ∧
     (touches r l.2.1 → ¬touches r l.2.2)) := by
  unfold touches
  decide +kernel

local instance table : Table Point where
  points := [0,1,2,3,4,5,6,7,8,9,10,11,12]
  nodup := by decide
  mem := by decide
  extra := 6
  order := rfl
  lines := rules
  three := by unfold different; decide
  unique := by
    intro l hl r hr x y ne lx rx ly ry
    rcases compare_lines l hl r hr with same|⟨u,v⟩
    · exact same
    rcases lx with rfl|rfl|rfl <;> rcases ly with rfl|rfl|rfl <;> grind

def cube (i : Point) := 5 ≤ i.val

theorem vertices : ∀ i : Point, Universal i ↔ i=0 ∨ i=1 := by
  have away : ∀ i : Point, i≠0 → i≠1 → ∃ j : Point, i≠j ∧
      ∀ l ∈ rules, ¬(touches l i ∧ touches l j) := by
    unfold touches
    decide +kernel
  intro i
  constructor
  · intro full
    by_cases hi : i=0
    · exact .inl hi
    right
    apply Classical.byContradiction
    intro h
    obtain ⟨j,ne,ok⟩ := away _ hi h
    obtain ⟨_,_,_,_,l,mem,li,lj,_⟩ := full j ne
    exact ok _ mem ⟨li,lj⟩
  rintro (rfl|rfl) <;> unfold Universal through touches <;> decide +kernel

theorem eight : size cube=8 := by
  have e : ∀ i : Point, bit (cube i) = if 5≤i.val then 1 else 0 := by
    intro i
    by_cases h : 5≤i.val
    · rw [ite_eq_left h,bit_true (show cube i from h)]
    rw [ite_eq_right h,bit_false (show ¬cube i from h)]
  rw [size,tally]
  simp only [e]
  rfl

theorem avoids : noLine cube := by
  unfold noLine cube touches
  decide +kernel

theorem gap {T : SetV Point} (ok : noLine T) (a b c : Point) (line : through a b c)
    (ha : T a) : bit (T b)+ bit (T c) ≤ 1 := by
  by_cases both : T b ∧ T c
  · exfalso
    obtain ⟨ab,ca,cb,l,hl,la,lb,lc⟩ := line
    have hb := both.1
    have hc := both.2
    apply ok _ hl
    intro i hi
    unfold touches at *
    grind
  by_cases hb : T b
  · rw [bit_false (show ¬T c from fun hc => both ⟨hb,hc⟩),Nat.add_zero]
    exact bit_le _
  rw [bit_false hb,Nat.zero_add]
  exact bit_le _

theorem large {T : SetV Point} (ok : noLine T) (big : 8 ≤ size T) :
    ∀ i, T i ↔ cube i := by
  have count : 8 ≤ bit (T 0)+bit (T 1)+bit (T 2)+bit (T 3)+bit (T 4)+bit (T 5)+bit (T 6)+bit (T 7)+bit (T 8)+bit (T 9)+bit (T 10)+bit (T 11)+bit (T 12) := by
    change 8 ≤ ([0,1,2,3,4,5,6,7,8,9,10,11,12].map (fun i => bit (T i))).sum at big
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Nat.add_zero,← Nat.add_assoc] at big
    exact big
  have h0 := bit_le (T 0)
  have h1 := bit_le (T 1)
  have h2 := bit_le (T 2)
  have h3 := bit_le (T 3)
  have h4 := bit_le (T 4)
  have h5 := bit_le (T 5)
  have h6 := bit_le (T 6)
  have h7 := bit_le (T 7)
  have h8 := bit_le (T 8)
  have h9 := bit_le (T 9)
  have h10 := bit_le (T 10)
  have h11 := bit_le (T 11)
  have h12 := bit_le (T 12)
  have n0 : ¬T 0 := by
    intro yes
    have p0_1_2 := gap ok 0 1 2 (by unfold through touches; decide) yes
    have p0_3_4 := gap ok 0 3 4 (by unfold through touches; decide) yes
    have p0_5_6 := gap ok 0 5 6 (by unfold through touches; decide) yes
    have p0_7_8 := gap ok 0 7 8 (by unfold through touches; decide) yes
    have p0_9_10 := gap ok 0 9 10 (by unfold through touches; decide) yes
    have p0_11_12 := gap ok 0 11 12 (by unfold through touches; decide) yes
    omega
  have f0 := bit_false n0
  have n1 : ¬T 1 := by
    intro yes
    have p1_0_2 := gap ok 1 0 2 (by unfold through touches; decide) yes
    have p1_3_5 := gap ok 1 3 5 (by unfold through touches; decide) yes
    have p1_4_8 := gap ok 1 4 8 (by unfold through touches; decide) yes
    have p1_6_7 := gap ok 1 6 7 (by unfold through touches; decide) yes
    have p1_9_12 := gap ok 1 9 12 (by unfold through touches; decide) yes
    have p1_10_11 := gap ok 1 10 11 (by unfold through touches; decide) yes
    omega
  have f1 := bit_false n1
  have n2 : ¬T 2 := by
    intro yes
    have p2_0_1 := gap ok 2 0 1 (by unfold through touches; decide) yes
    have p2_5_7 := gap ok 2 5 7 (by unfold through touches; decide) yes
    have p2_6_8 := gap ok 2 6 8 (by unfold through touches; decide) yes
    have p2_9_11 := gap ok 2 9 11 (by unfold through touches; decide) yes
    have p2_10_12 := gap ok 2 10 12 (by unfold through touches; decide) yes
    omega
  have f2 := bit_false n2
  have n3 : ¬T 3 := by
    intro yes
    have p3_0_4 := gap ok 3 0 4 (by unfold through touches; decide) yes
    have p3_1_5 := gap ok 3 1 5 (by unfold through touches; decide) yes
    have p3_6_10 := gap ok 3 6 10 (by unfold through touches; decide) yes
    have p3_7_11 := gap ok 3 7 11 (by unfold through touches; decide) yes
    have p3_8_12 := gap ok 3 8 12 (by unfold through touches; decide) yes
    omega
  have f3 := bit_false n3
  have n4 : ¬T 4 := by
    intro yes
    have p4_0_3 := gap ok 4 0 3 (by unfold through touches; decide) yes
    have p4_1_8 := gap ok 4 1 8 (by unfold through touches; decide) yes
    have p4_5_10 := gap ok 4 5 10 (by unfold through touches; decide) yes
    have p4_6_9 := gap ok 4 6 9 (by unfold through touches; decide) yes
    have p4_7_12 := gap ok 4 7 12 (by unfold through touches; decide) yes
    omega
  have f4 := bit_false n4
  have all : ∀ i : Point, cube i → i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 := by
    unfold cube
    decide
  have low : ∀ i : Point, ¬cube i → i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by
    unfold cube
    decide
  intro i
  constructor
  · intro ht
    apply Classical.byContradiction
    intro lo
    rcases low i lo with rfl|rfl|rfl|rfl|rfl <;> contradiction
  intro hi
  apply Classical.byContradiction
  intro no
  have eq := bit_false no
  rcases all i hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

theorem maximal : Independence Point 8 := by
  refine ⟨⟨cube,avoids,eight⟩,?_⟩
  intro T ok
  apply Nat.le_of_not_gt
  intro huge
  have same : T=cube := funext fun i => propext (large ok (by omega) i)
  rw [same,eight] at huge
  omega

theorem unbroken : ¬SplitsAt (0 : Point) 8 := by
  rintro ⟨b,d,line,T,sub,td,big,ok⟩
  have pairs : ∀ b d : Point, through 0 b d → cube d → cube b := by
    unfold through touches cube
    decide +kernel
  have on := large ok big
  exact (sub _ ((on b).mpr (pairs _ _ line ((on d).mp td)))).2 rfl

theorem broken : SplitsAt (1 : Point) 8 := by
  refine ⟨3,5,?_,cube,?_,by unfold cube; decide, Nat.le_of_eq eight.symm,avoids⟩
  · unfold through touches
    decide
  unfold others cube
  decide

theorem two_times (t : Nat) :
    (first t ((0 : Point),0) ↔ 63 ≤ t) ∧
    (first t ((1 : Point),1) ↔ 65 ≤ t) := by
  have clear := maximal.uncovered (by decide)
  have u := fixed_double maximal clear ((vertices 0).mpr (.inl rfl)) t
  have v := fixed_double maximal clear ((vertices 1).mpr (.inr rfl)) t
  rw [localIndex,ite_eq_right unbroken] at u
  rw [localIndex,ite_eq_left broken] at v
  exact ⟨u,v⟩

#print axioms two_times

end Unequal

end
end Triples
