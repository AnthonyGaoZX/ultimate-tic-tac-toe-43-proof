import Triples.Lower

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

local notation "Board" => Position Sq
local notation "Limit" => (4 * Dim + 20)

def Strong (a b d : Sq) (h : Nat) :=
  through a b d ∧ ∀ T : Sites, (∀ i, T i → others a b i) → T d → noLine T → size T ≤ h
def AttackPoint (a : Sq) (h : Nat) := ∀ b : Sq, a≠b → ∃ d, Strong a b d h


variable {u : Position Sq} {a b c d f i j k p q : Sq} {R S : SetV Sq} {P Q : Prop}
    {h t : Nat}

theorem Strong.distinct (s : Strong a b d h) : different a b d :=
  ⟨s.1.1,Ne.symm s.1.2.1,Ne.symm s.1.2.2.1⟩

theorem Strong.hit {T : Sites} (s : Strong a b d h)
    (ha : T a) (hb : T b) (hd : T d) : HitLine T := by
  obtain ⟨ab,da,db,l,ok,la,lb,ld⟩ := s.1
  refine ⟨l,ok,?_⟩
  intro i hi
  unfold touches at la lb ld hi
  grind

namespace Attack

def liveExits (R S : Sites) (P Q : Prop) := size R + size S + bit P + bit Q
def home (a _b d : Sq) (R : Sites) (P Q : Prop) : Sites :=
  fun i => R i ∨ (i=a ∧ P) ∨ (i=d ∧ Q)
def far (b d : Sq) (S : Sites) (P Q : Prop) : Sites :=
  fun i => S i ∨ (i=b ∧ P ∧ Q) ∨ (i=d ∧ (P ∨ Q))
def phase (b d f : Sq) (R S : Sites) (P Q : Prop) :=
  (f=b ∧ ((P ∨ Q) ∨ (∃ j, R j ∧ ¬S j ∧ ∀ i, R i → S i ∨ i=j))) ∨
  (f=d ∧ ¬P ∧ ¬Q ∧ ∀ i, R i → S i)

structure Outer (u : Board) (a b d i : Sq) (r s : Prop) : Prop where
  mark : u.mark true i a
  first : grid u i b ↔ r ∧ s
  second : grid u i d ↔ r ∨ s
  played : ¬(r ∧ s) → u.mark true i b
  claimed : ¬r → ¬s → u.owner true i

structure PositionOK (u : Board) (a b d f : Sq) (R S : Sites) (P Q : Prop) : Prop where
  aim : u.active = Triples.aim (grid u) f
  active : phase b d f R S P Q
  gridB : ∀ i, grid u b i ↔ home a b d R P Q i
  gridD : ∀ i, grid u d i ↔ far b d S P Q i
  safe : ∀ i, others a b i → ¬u.owner false i
  da : u.mark true d a
  db : ¬(P ∧ Q) → u.mark true d b
  held : ¬P → ¬Q → u.owner true d
  inB : ∀ i, R i → outer a b d i
  inD : ∀ i, S i → outer a b d i
  waiting : P ∨ Q → ∀ i, outer a b d i → S i
  outside : ∀ i, outer a b d i → Outer u a b d i (R i) (S i)

theorem clear (a b : Sq) (safe : ∀ i, others a b i → ¬u.owner false i) :
    ¬u.Won false := by
  rintro ⟨l,hl,all⟩
  apply noLine.pair a b l hl
  intro i hi
  have no := safe i
  have own := all _ hi
  unfold others at no
  unfold pair
  grind

theorem PositionOK.done (w : PositionOK u a b d f R S P Q)
    (s : Strong a b d h) (enough : liveExits R S P Q + h ≤ Dim) :
    u.Won true := by
  have nd := s.distinct
  have dim := num_outer nd
  unfold liveExits at enough
  have off : ¬(P∨Q) := by
    intro test
    have full := size_mono (w.waiting test)
    have pos : 0 < bit P + bit Q := by unfold bit; split <;> split <;> grind
    omega
  let T := fun i => others a b i ∧ ¬ (R i ∨ S i)
  have inT : T d := ⟨⟨Ne.symm nd.2.1,Ne.symm nd.2.2⟩,by
    have := w.inB d
    have := w.inD d
    unfold outer at *
    grind⟩
  have large : h < size T := by
    have c := diff_bound (others a b) (fun i => R i ∨ S i)
    have := union_bound R S
    have := num_others nd.1
    unfold T
    omega
  obtain ⟨l,hl,all⟩ : HitLine T := by
    apply Classical.byContradiction
    intro miss
    have none : noLine T := fun l hl hit => miss ⟨l,hl,hit⟩
    exact Nat.not_le_of_gt large (s.2 T (fun _ h => h.1) inT none)
  refine ⟨l,hl,?_⟩
  intro i hi
  by_cases eq : i=d
  · subst i
    exact w.held (by grind) (by grind)
  obtain ⟨z,r⟩ := all _ hi
  exact (w.outside _ ⟨z,eq⟩).claimed (by grind) (by grind)

theorem PositionOK.available (w : PositionOK u a b d f R S P Q)
    (long : Dim < liveExits R S P Q + h) (limit : h ≤ Dim) :
    ∃ j, grid u f j := by
  rcases w.active with ⟨rfl,pp|⟨k,openB,_⟩⟩|⟨rfl,noP,noQ,sub⟩
  · rcases pp with t|t
    · exact ⟨a,(w.gridB _).mpr (.inr (.inl ⟨rfl,t⟩))⟩
    · exact ⟨d,(w.gridB _).mpr (.inr (.inr ⟨rfl,t⟩))⟩
  · exact ⟨k,(w.gridB _).mpr (.inl openB)⟩
  have le := size_mono sub
  unfold liveExits at long
  rw [bit_false noP,bit_false noQ] at long
  obtain ⟨i,hi⟩ := pick (S:=S) (by omega)
  exact ⟨i,(w.gridD _).mpr (.inl hi)⟩

theorem PositionOK.still (w : PositionOK u a b d f R S P Q)
    (j i : Sq) (out : others a b i) :
    ¬ (u.play false (f,j)).owner false i := by
  have old := w.safe i out
  rw [owner_after]
  have fg := w.active
  have hold := w.held
  unfold phase at fg
  unfold others at out
  simp only [Bool.not_false]
  grind

end Attack

end
end Triples
