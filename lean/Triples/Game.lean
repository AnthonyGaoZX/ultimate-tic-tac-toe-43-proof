import Triples.Route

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

/- The board records the moves of each player and the permanent owners.
The team true is X. Blank legality and the next prescribed field are
computed directly from the marks. -/
structure Position (V : Type) where
  mark : Bool → V → V → Prop
  owner : Bool → V → Prop
  active : Option V

local notation "Board" => Position Sq
local notation "Limit" => (4 * Dim + 20)

def HitLine (S : Sites) := ∃ l ∈ lines, ∀ i, touches l i → S i
def empty : Board := ⟨fun _ _ _ => False,fun _ _ => False,none⟩

def grid (u : Board) : Grid := fun i j => ¬u.mark true i j ∧ ¬u.mark false i j

def Position.Won (u : Board) (x : Bool) : Prop := HitLine (u.owner x)
def Position.moves (u : Board) (m : Sq × Sq) :=
  allows u.active m.1 ∧ grid u m.1 m.2

def Position.play (u : Board) (x : Bool) (m : Sq × Sq) : Board :=
  let C := fun y i j => u.mark y i j ∨ (y=x ∧ i=m.1 ∧ j=m.2)
  { mark := C
    owner := fun y i => u.owner y i ∨
        (y=x ∧ i=m.1 ∧ ¬u.owner (!y) i ∧ HitLine (C y i))
    active := aim (erase (grid u) m.1 m.2) m.2 }

def Force : Nat → Bool → Board → Prop
  | 0, _, u => u.Won true
  | t+1, x, u => u.Won true ∨ (¬u.Won false ∧ (∃ m, u.moves m) ∧
    if x then ∃ m, u.moves m ∧ Force t false (u.play true m)
    else ∀ m, u.moves m → Force t true (u.play false m))

variable {u : Position Sq} {i j k a b : Sq} {x : Bool} {n : Nat}

theorem grid_play' (u : Board) (x : Bool) (i j : Sq) :
    grid (u.play x (i,j)) = erase (grid u) i j := by
  apply grid_eq
  intro a b
  cases x <;> simp [grid,Position.play,erase] <;> grind

theorem next_active (u : Board) (x : Bool) (i j : Sq) :
    (u.play x (i,j)).active = aim (grid (u.play x (i,j))) j := by
  rw [grid_play']
  rfl

theorem mark_after (u : Board) (x : Bool) (i j : Sq) (y : Bool) (a b : Sq) :
    (u.play x (i,j)).mark y a b ↔ u.mark y a b ∨ (y=x ∧ a=i ∧ b=j) := Iff.rfl

theorem owner_after (u : Board) (x : Bool) (i j : Sq) (y : Bool) (a : Sq) :
    (u.play x (i,j)).owner y a ↔ u.owner y a ∨
    (y=x ∧ a=i ∧ ¬u.owner (!y) a ∧ HitLine ((u.play x (i,j)).mark y a)) := Iff.rfl

theorem Force.won (h : u.Won true) (n : Nat) (x : Bool) : Force n x u := by
  cases n
  · exact h
  · exact .inl h

theorem Force.mono {t : Nat} (h : Force t x u) : Force (t+1) x u := by
  induction t generalizing u x with
  | zero => exact .inl h
  | succ t ih =>
    rw [Force] at h ⊢
    rcases h with done|⟨safe,move,step⟩
    · exact .inl done
    refine .inr ⟨safe,move,?_⟩
    cases x
    · simp only [Bool.false_eq_true,↓reduceIte] at step ⊢
      exact fun m leg => ih (step m leg)
    · obtain ⟨m,leg,go⟩ := step
      exact ⟨m,leg,ih go⟩

theorem Force.more {k : Nat} (h : Force n x u) (bound : n ≤ k) : Force k x u := by
  induction bound with
  | refl => exact h
  | step _ ih => exact ih.mono

theorem force_take (h : Force (n+1) true u) (safe : ¬u.Won true) :
    ∃ i j, allows u.active i ∧ grid u i j ∧ Force n false (u.play true (i,j)) := by
  rw [Force] at h
  obtain ⟨⟨i,j⟩,⟨ha,hg⟩,hw⟩ := (h.resolve_left safe).2.2
  exact ⟨i,j,ha,hg,hw⟩

theorem force_send (h : Force (n+1) false u) (safe : ¬u.Won true)
    (ha : allows u.active i) (hg : grid u i j) :
    Force n true (u.play false (i,j)) := by
  rw [Force] at h
  exact (h.resolve_left safe).2.2 (i,j) ⟨ha,hg⟩

theorem force_one (h : Force 1 false u) : u.Won true := by
  rw [Force] at h
  rcases h with done|⟨_,⟨⟨i,j⟩,leg⟩,all⟩
  · exact done
  have win : (u.play false (i,j)).Won true := all _ leg
  obtain ⟨l,ok,own⟩ := win
  exact ⟨l,ok,fun k hk => ((owner_after _ _ _ _ _ _).mp (own k hk)).resolve_right
    (fun t => nomatch t.1)⟩

theorem take_step (safe : ¬u.Won false) (ok : u.moves (i,j))
    (h : Force n false (u.play true (i,j))) : Force (n+1) true u :=
  .inr ⟨safe,⟨_,ok⟩,(show ∃ m, u.moves m ∧ Force n false (u.play true m)
    from ⟨_,ok,h⟩)⟩

theorem all_replies (safe : ¬u.Won false) (exists_legal : ∃ m, u.moves m)
    (all : ∀ i j, u.moves (i,j) → Force n true (u.play false (i,j))) :
    Force (n+1) false u :=
  .inr ⟨safe,exists_legal,(show ∀ m, u.moves m → Force n true (u.play false m)
    from fun _ => all _ _)⟩

end
end Triples
