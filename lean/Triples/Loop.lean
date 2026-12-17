import Triples.Middle

namespace Triples
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000

variable {Sq : Type} [Table Sq]
local notation "Sites" => SetV Sq
local notation "Profile" => ProfileV Sq
local notation "Grid" => GridV Sq
local notation "Goal" => GoalV Sq
local notation "Line" => Triple Sq
local notation "lines" => (Table.lines (V:=Sq))
local notation "Dim" => (Table.extra (V:=Sq) + 4)

def base (a b k c : Sq) (U : Sites) :=
  erase (both (both (wheel a b U) b k) k c) c c
def circle (a b : Sq) (U : Sites) := edge (wheel a b U) b a

variable {a b c k : Sq} {n : Nat} {U : SetV Sq} {P : GoalV Sq}

theorem base_ok (diff : different a b c) (sub : ∀ i, U i → others a b i)
    (uk : U k) : Arena (base a b k c U) a b c := by
  have ab := diff.1
  have ca := Ne.symm diff.2.1
  have kb := (sub k uk).2
  have na : ¬U a := fun h => (sub _ h).1 rfl
  have nb : ¬U b := fun h => (sub _ h).2 rfl
  apply Arena.make diff
  · have start : Sym (wheel a b U) := by unfold Sym wheel; grind
    have pre := (start.both b k).both k c
    intro i j
    have := pre i j
    change (_ ∧ ¬_) ↔ (_ ∧ ¬_)
    grind
  · unfold base emptyRow both wheel erase others
    grind
  · unfold base both wheel erase others
    grind
  · simp [base,erase]
  · intro i j hi hj
    unfold base both erase wheel
    exact ⟨⟨⟨⟨⟨.inl ⟨hi.1,hj.1⟩, fun z => hi.1.2 z.1⟩,fun z => hj.1.2 z.2⟩,
      fun z => hj.2 z.2⟩, fun z => hi.2 z.1⟩,fun z => hi.2 z.1⟩

theorem base_size (diff : different a b c) (sub : ∀ i, U i → others a b i)
    (uk : U k) :
    outlay (base a b k c U) a b c + bit (k≠c) = (Dim-1) + size U := by
  have be := base_ok diff sub uk
  have cb := Ne.symm diff.2.2
  have ka := (sub k uk).1
  have kb := (sub k uk).2
  have na : ¬U a := fun h => (sub _ h).1 rfl
  have nb : ¬U b := fun h => (sub _ h).2 rfl
  rw [be.tickets]
  have first : size (base a b k c U b) + 1 = size U := by
    have eq : size (base a b k c U b) = size (fun i => U i ∧ i≠k) := by
      apply size_eq
      intro i
      unfold base both erase wheel others
      grind
    rw [eq,drop_eq uk]
  have second : supply (base a b k c U) (outer a b c) c + bit (k≠c) = Dim := by
    have eq : supply (base a b k c U) (outer a b c) c =
        size (fun i => outer a b c i ∧ i≠k) := by
      apply size_eq
      have ca := Ne.symm diff.2.1
      unfold outer base both erase wheel others
      grind
    have mem : (outer a b c k) = (k≠c) := propext (and_iff_right (sub k uk))
    have x := size_decomp (outer a b c) k
    rw [mem,be.width] at x
    rw [eq]
    exact x
  omega

theorem erase_loop (ne : a≠b) (sub : ∀ i, U i → others a b i)
    (uk : U k) :
    erase (erase (circle a b U) b k) k b = circle a b (without U k) := by
  have ka := (sub k uk).1
  have kb := (sub k uk).2
  apply grid_eq
  unfold circle edge wheel erase without others
  grind

theorem change_course (diff : different a b c) (sub : ∀ i, U i → others a b i)
    (uk : U k) (time : n ≤ Dim+size U)
    (O : Replies n (erase (erase (circle a b U) b k) k c)
        (aim (erase (erase (circle a b U) b k) k c) c) (shift P k)) :
    ∃ v, P v ∧ Mid a b U v := by
  have ab := diff.1
  have ac := diff.2.1
  have bc := diff.2.2
  have ka := (sub k uk).1
  have kb := (sub k uk).2
  have atK := sub k uk
  have atC : others a b c := ⟨Ne.symm ac,Ne.symm bc⟩
  have s := base_ok diff sub uk
  have cost := base_size diff sub uk
  have linked (i : Sq) (arc : base a b k c U b i) : U i ∧ i≠k := by
    unfold base erase both erase wheel others at arc
    grind
  by_cases kc : k=c
  · subst c
    have reverse : erase (erase (circle a b U) b k) k k k b := by
      unfold erase circle edge wheel
      grind
    have space : erase (erase (erase (circle a b U) b k) k k) k b b a := by
      unfold erase circle edge
      grind
    have next := O.next reverse ⟨a,space⟩
    have eq : erase (erase (erase (circle a b U) b k) k k) k b =
        edge (base a b k k U) b a := by
      apply grid_eq
      unfold base circle both erase edge
      grind
    rw [eq] at next
    rw [bit_false (show ¬k≠k by simp)] at cost
    apply mid_b (n:=n) (j:=0) s sub uk linked s.cc (by omega)
    rw [wait_zero]
    exact next
  · have loop : erase (erase (circle a b U) b k) k c c c := by
      unfold erase circle edge wheel
      grind
    have space : erase (erase (erase (circle a b U) b k) k c) c c c k := by
      unfold erase circle edge wheel
      grind
    have next := O.next loop ⟨k,space⟩
    have eq : erase (erase (erase (circle a b U) b k) k c) c c =
        corridor (base a b k c U) a b k c := by
      apply grid_eq
      unfold corridor base circle both erase edge wheel
      grind
    rw [eq] at next
    rw [bit_true kc] at cost
    have miss1 : ¬base a b k c U c k := by simp [base,both,erase]
    have miss2 : ¬base a b k c U k b := by simp [base,both,erase]
    exact mid_c s sub uk linked kc miss1 miss2 (by omega) next


end
end Triples
