import UT3.History

/-! Counting subsets of the nine labels. No library beyond Lean. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical


abbrev Sites := Sq → Prop
abbrev Profile := Sq → Nat
abbrev Grid := Sq → Sq → Prop
abbrev Goal := Profile → Prop

def tally (f : Profile) :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8

def bit (A : Prop) : Nat := if A then 1 else 0
@[simp] theorem bit_true {A : Prop} (h : A) : bit A = 1 := ite_eq_left h
@[simp] theorem bit_false {A : Prop} (h : ¬A) : bit A = 0 := ite_eq_right h

theorem bit_le (A : Prop) : bit A ≤ 1 := by unfold bit; split <;> decide

def size (A : Sites) : Nat := tally (fun i => bit (A i))

def single (p : Sq) : Profile := fun i => if i=p then 1 else 0
theorem total_unit : ∀ p : Sq, tally (single p) = 1 := by decide
theorem bit_unit (p : Sq) : tally (fun i => bit (i=p)) = 1 := by
  rw [← total_unit p]
  have h : (fun i => bit (i=p)) = single p := by
    funext i
    by_cases e : i=p <;> simp [e,single]
  rw [h]

theorem tally_plus (f g : Profile) :
    tally (fun i => f i + g i) = tally f + tally g := by
  simp only [tally]
  omega

theorem tally_le {f g : Profile} (h : ∀ i, f i ≤ g i) : tally f ≤ tally g := by
  unfold tally
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (h 0) (h 1)) (h 2)) (h 3)) (h 4))
    (h 5)) (h 6)) (h 7)) (h 8)

theorem size_mono {S T : Sites} (h : ∀ i, S i → T i) : size S ≤ size T := by
  apply tally_le
  intro i
  by_cases e : S i
  · rw [bit_true e, bit_true (h i e)]; exact Nat.le_refl _
  · rw [bit_false e]; omega

theorem size_eq {S T : Sites} (h : ∀ i, S i ↔ T i) : size S = size T := by
  rw [show S = T from funext fun i => propext (h i)]

theorem size_all : size (fun _ => True) = 9 := by simp [size,tally]
theorem size_none : size (fun _ => False) = 0 := by simp [size,tally]

theorem size_bound (S : Sites) : size S ≤ 9 :=
  size_all ▸ size_mono (S:=S) (T:=fun _ => True) (by simp)

theorem drop_eq {S : Sites} {p : Sq} (hp : S p) :
    size (fun i => S i ∧ i ≠ p) + 1 = size S := by
  unfold size
  rw [← bit_unit p, ← tally_plus]
  apply congrArg tally
  funext i
  by_cases e : i=p
  · subst i; simp [hp]
  · simp [e]

theorem drop_le (S : Sites) (p : Sq) :
    size S ≤ size (fun i => S i ∧ i ≠ p) + 1 := by
  by_cases hp : S p
  · rw [drop_eq hp]; exact Nat.le_refl _
  · exact Nat.le_succ_of_le (size_mono fun _ hi => ⟨hi, by grind⟩)

theorem insert_eq {S : Sites} {p : Sq} (hp : ¬ S p) :
    size (fun i => S i ∨ i = p) = size S + 1 := by
  have h := drop_eq (S:=fun i => S i ∨ i=p) (p:=p) (Or.inr rfl)
  rw [← h]
  congr 1
  exact size_eq (by grind)

theorem size_zero {S : Sites} (h : ∀ i, ¬ S i) : size S = 0 :=
  (size_eq (T:=fun _ => False) (by simp [h])).trans size_none

theorem pick {S : Sites} (h : 0 < size S) : ∃ i, S i :=
  Classical.byContradiction fun hn => (Nat.ne_of_gt h) (size_zero fun i hi => hn ⟨i,hi⟩)

theorem size_pos {S : Sites} {p : Sq} (hp : S p) : 0 < size S := by
  have := drop_eq hp
  omega

theorem small_iff {S : Sites} : size S ≤ 1 ↔ ∀ i j, S i → S j → i=j := by
  constructor
  · intro h i j hi hj
    apply Classical.byContradiction
    intro ne
    have hp := size_pos (S:=fun k => S k ∧ k ≠ j) (p:=i) ⟨hi,ne⟩
    have := drop_eq hj
    omega
  · intro h
    by_cases hn : 0 < size S
    · obtain ⟨p,hp⟩ := pick hn
      have h0 := size_zero (S:=fun i => S i ∧ i ≠ p) (by grind)
      have := drop_eq hp
      omega
    · omega

theorem complement (S : Sites) : size S + size (fun i => ¬S i) = 9 := by
  unfold size
  rw [← tally_plus, ← size_all]
  apply congrArg tally
  funext i
  by_cases e : S i <;> simp [e]

theorem union_bound (S T : Sites) :
    size (fun i => S i ∨ T i) ≤ size S + size T := by
  unfold size
  rw [← tally_plus]
  apply tally_le
  intro i
  by_cases a : S i <;> by_cases b : T i <;> simp [a,b]

theorem diff_bound (S T : Sites) :
    size S ≤ size (fun i => S i ∧ ¬ T i) + size T :=
  Nat.le_trans (size_mono (by grind)) (union_bound _ _)

theorem choose_outside {S T : Sites} (h : size T < size S) :
    ∃ i, S i ∧ ¬ T i := by
  apply pick
  have := diff_bound S T
  omega

theorem partition (S T : Sites) :
    size (fun i => S i ∧ T i) + size (fun i => S i ∧ ¬ T i) = size S := by
  unfold size
  rw [← tally_plus]
  apply congrArg tally
  funext i
  by_cases e : T i <;> simp [e]

theorem size_decomp (S : Sites) (p : Sq) :
    size (fun i => S i ∧ i ≠ p) + bit (S p) = size S := by
  by_cases h : S p
  · rw [bit_true h]; exact drop_eq h
  · rw [bit_false h, Nat.add_zero]
    apply size_eq
    grind

theorem pigeon {S T : Sites} (h : size T < size S) (sub : ∀ i, S i → T i) : False := by
  have := size_mono sub
  omega

theorem eq_on_sum {S T U V : Sites}
    (h : ∀ i, bit (S i) + bit (T i) = bit (U i) + bit (V i)) :
    size S + size T = size U + size V := by
  unfold size
  rw [← tally_plus, ← tally_plus]
  exact congrArg tally (funext h)

end
end UT3.Kernel
