import Init

/-! A finite set with a family of unordered triples, each listed in one
orientation. Every pair belongs to at most one triple. The number of
points is extra + 7, where extra is an arbitrary natural number. -/
namespace Triples
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000

abbrev Triple (V : Type) := V × V × V
abbrev SetV (V : Type) := V → Prop
abbrev ProfileV (V : Type) := V → Nat
abbrev GridV (V : Type) := V → V → Prop
abbrev GoalV (V : Type) := ProfileV V → Prop

def different {V : Type} (a b c : V) : Prop := a≠b ∧ a≠c ∧ b≠c
def touches {V : Type} (l : Triple V) (i : V) :=
  i=l.1 ∨ i=l.2.1 ∨ i=l.2.2

class Table (V : Type) where
  points : List V
  nodup : points.Nodup
  mem : ∀ p, p ∈ points
  extra : Nat
  order : points.length = extra + 7
  lines : List (Triple V)
  three : ∀ l ∈ lines, different l.1 l.2.1 l.2.2
  unique : ∀ l ∈ lines, ∀ m ∈ lines, ∀ x y : V,
    x≠y → touches l x → touches m x → touches l y → touches m y → l=m


variable {Sq : Type} [Table Sq]
local notation "Sites" => SetV Sq
local notation "Profile" => ProfileV Sq
local notation "Grid" => GridV Sq
local notation "Goal" => GoalV Sq
local notation "Line" => Triple Sq
local notation "lines" => (Table.lines (V:=Sq))
local notation "M" => (Table.extra (V:=Sq) + 4)

def tally (f : Profile) := ((Table.points (V:=Sq)).map f).sum

def bit (A : Prop) : Nat := if A then 1 else 0
@[simp] theorem bit_true {A : Prop} (h : A) : bit A = 1 := ite_eq_left h
@[simp] theorem bit_false {A : Prop} (h : ¬A) : bit A = 0 := ite_eq_right h

theorem bit_le (A : Prop) : bit A ≤ 1 := by unfold bit; split <;> decide

def size (A : Sites) : Nat := tally (fun i => bit (A i))

def single (p : Sq) : Profile := fun i => if i=p then 1 else 0

theorem unit_total (p : Sq) (L : List Sq) (nd : L.Nodup) :
    (L.map (single p)).sum = if p∈L then 1 else 0 := by
  induction L with
  | nil => simp
  | cons x rest ih =>
    obtain ⟨fresh,nodup⟩ := List.nodup_cons.mp nd
    simp only [List.map_cons,List.sum_cons,ih nodup,List.mem_cons]
    unfold single
    split <;> split <;> split <;> grind

theorem total_unit (p : Sq) : tally (single p) = 1 := by
  unfold tally
  rw [unit_total p _ Table.nodup, ite_eq_left (Table.mem _)]

theorem bit_unit (p : Sq) : tally (fun i => bit (i=p)) = 1 := by
  rw [← total_unit p]
  have h : (fun i => bit (i=p)) = single p := by
    funext i
    by_cases e : i=p <;> simp [e,single]
  rw [h]

theorem tally_plus (f g : Profile) :
    tally (fun i => f i + g i) = tally f + tally g := by

  unfold tally
  generalize Table.points (V:=Sq) = L
  induction L with
  | nil => simp
  | cons x l ih => simp only [List.map_cons,List.sum_cons,ih]; omega

theorem tally_le {f g : Profile} (h : ∀ i, f i ≤ g i) : tally f ≤ tally g := by
  unfold tally
  generalize Table.points (V:=Sq) = L
  induction L with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (h x) ih

theorem size_mono {S T : Sites} (h : ∀ i, S i → T i) : size S ≤ size T := by
  apply tally_le
  intro i
  by_cases e : S i
  · rw [bit_true e, bit_true (h i e)]; exact Nat.le_refl _
  · rw [bit_false e]; omega

theorem size_eq {S T : Sites} (h : ∀ i, S i ↔ T i) : size S = size T := by
  rw [show S = T from funext fun i => propext (h i)]


theorem size_all : size (fun _ : Sq => True) = M+3 := by
  have h (l : List Sq) : (l.map (fun _ => bit True)).sum = l.length := by
    induction l with
    | nil => simp
    | cons _ _ ih => simp only [List.map_cons,List.sum_cons,ih,List.length_cons]; simp [Nat.add_comm]
  unfold size tally
  rw [h,Table.order]

theorem size_none : size (fun _ : Sq => False) = 0 := by
  unfold size tally
  generalize Table.points (V:=Sq) = L
  induction L with
  | nil => simp
  | cons x l ih => simp only [List.map_cons,List.sum_cons,ih]; simp

theorem size_bound (S : Sites) : size S ≤ M+3 := by
  rw [←size_all]
  exact size_mono (by simp)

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

theorem complement (S : Sites) : size S + size (fun i => ¬S i) = M+3 := by
  rw [← size_all]
  unfold size
  rw [← tally_plus]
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
end Triples
