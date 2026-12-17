import UT3.Kernel.Route

/-! Small geometric facts about actual rows, columns and diagonals. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical


def different (a b c : Sq) : Prop := a≠b ∧ a≠c ∧ b≠c
def others (a b : Sq) : Sites := fun i => i ≠ a ∧ i ≠ b
def outer (a b c : Sq) : Sites := fun i => others a b i ∧ i ≠ c
def pair (a b : Sq) : Sites := fun i => i=a ∨ i=b
def trio (a b c : Sq) : Sites := fun i => i=a ∨ i=b ∨ i=c

theorem num_pair {a b : Sq} (ne : a≠b) : size (pair a b) = 2 := by
  have h : ¬ (fun i : Sq => i=a) b := Ne.symm ne
  unfold pair
  rw [insert_eq (S:=fun i => i=a) (p:=b) h]
  have t : size (fun i => i=a) = 1 := bit_unit a
  rw [t]

theorem num_others {a b : Sq} (ne : a≠b) : size (others a b) = 7 := by
  have h := complement (pair a b)
  rw [num_pair ne] at h
  have z : size (others a b) = size (fun i => ¬pair a b i) := by
    apply size_eq
    simp [others,pair]
  omega

theorem num_outer {a b c : Sq} (dif : different a b c) : size (outer a b c) = 6 := by
  have d := drop_eq (S:=others a b) (p:=c) ⟨Ne.symm dif.2.1,Ne.symm dif.2.2⟩
  rw [num_others dif.1] at d
  unfold outer
  omega

theorem line_diff : ∀ l ∈ lines, different l.1 l.2.1 l.2.2 := by
  simp [lines,different]

theorem touch_three (l : Line) {P : Sites} :
    (∀ i, touches l i → P i) ↔ P l.1 ∧ P l.2.1 ∧ P l.2.2 := by
  simp [touches]

theorem noLine.pair (a b : Sq) : noLine (UT3.Kernel.pair a b) := by
  intro l hl he
  have hh := (touch_three _).mp he
  have dh := line_diff l hl
  unfold different at dh
  unfold UT3.Kernel.pair at hh
  grind

def through (a b : Sq) (c : Sq) : Prop :=
  a≠b ∧ c≠a ∧ c≠b ∧ ∃ l ∈ lines, touches l a ∧ touches l b ∧ touches l c

theorem one_line : ∀ l ∈ lines, ∀ m ∈ lines, ∀ a b : Sq,
    a≠b → touches l a → touches m a → touches l b → touches m b → l=m := by
  unfold touches
  decide +kernel

theorem one_third (a b : Sq) : size (through a b) ≤ 1 := by
  rw [small_iff]
  rintro i j ⟨ne,ia,ib,l,hl,la,lb,li⟩ ⟨_,ja,jb,m,hm,ma,mb,mj⟩
  have same := one_line l hl m hm a b ne la ma lb mb
  subst m
  unfold touches at *
  grind

theorem noLine.three {a b c : Sq} (h : ¬ through a b c) : noLine (trio a b c) := by
  intro l hl he
  have hh := (touch_three _).mp he
  have diff := line_diff l hl
  unfold different at diff
  unfold trio at hh
  apply h
  refine ⟨?_,?_,?_,l,hl,?_,?_,?_⟩ <;> unfold touches at * <;> grind

theorem noLine.insert {S : Sites} {p : Sq} (ok : noLine S)
    (h : ∀ a b, S a → S b → ¬ through a b p) :
    noLine (fun i => S i ∨ i=p) := by
  intro l hl bad
  obtain ⟨x,y,z⟩ := (touch_three l).mp bad
  have dx := line_diff l hl
  unfold different at dx
  have notAll := (mt (touch_three l).mpr (ok l hl))
  have t : ∀ a b c, S a → S b → a≠b → c≠a → c≠b →
      touches l a → touches l b → touches l c → c≠p := by
    intro a b c sa sb ab ca cb la lb lc hp
    subst c
    exact h a b sa sb ⟨ab,ca,cb,l,hl,la,lb,lc⟩
  have t1 := t l.1 l.2.1 l.2.2
  have t2 := t l.1 l.2.2 l.2.1
  have t3 := t l.2.1 l.2.2 l.1
  unfold touches at t1 t2 t3
  clear t bad
  grind

theorem swap_through {a b p : Sq} (h : through a b p) : through b a p := by
  obtain ⟨ne,x,y,l,hl,la,lb,lp⟩ := h
  exact ⟨Ne.symm ne,y,x,l,hl,lb,la,lp⟩

theorem extend_trio {a b c : Sq} {S T : Sites} (num : 3 < size T)
    (sub : ∀ i, S i → trio a b c i) (ok : noLine S) :
    ∃ p, T p ∧ noLine (fun i => S i ∨ i=p) := by
  let ban : Sites := fun i => (through a b i ∨ through a c i) ∨ through b c i
  have bound : size ban ≤ 3 := by
    have u := union_bound (fun i => through a b i ∨ through a c i) (through b c)
    have v := union_bound (through a b) (through a c)
    have := one_third a b
    have := one_third a c
    have := one_third b c
    unfold ban
    omega
  obtain ⟨p,inT,out⟩ := choose_outside (Nat.lt_of_le_of_lt bound num)
  refine ⟨p,inT,ok.insert ?_⟩
  intro x y sx sy meet
  have rx := sub x sx
  have ry := sub y sy
  have same := swap_through meet
  have xy := meet.1
  unfold trio at rx ry
  unfold ban at out
  grind

end
end UT3.Kernel
