import UT3.Plain
import Triples.Nine

/-! Compare the two mathematical games without using the fixed-board
solution. Validity asks only that the entries are in {0,1,2}. It imposes
no geometric or reachability conditions. -/
namespace UT3.Agreement
noncomputable section
open scoped Classical
set_option maxHeartbeats 900000

attribute [local instance] Triples.Nine.table

def Valid (p : Plain) := (∀ i j, p.spot i j ≤ 2) ∧ ∀ i, p.owns i ≤ 2

def translate (p : Plain) : Triples.Position Sq :=
  ⟨fun x i j => p.spot i j=color x,fun x i => p.owns i=color x,p.active⟩

variable {p : Plain} {m : Move}

theorem line_iff (w : Sq → Nat) (x : Bool) :
    aligns (fun i => w i == color x) = true ↔
      Triples.HitLine (fun i => w i = color x) := by
  rw [aligns,List.any_eq_true]
  constructor
  · rintro ⟨⟨a,b,c⟩,hl,e⟩
    simp only [Bool.and_eq_true,beq_iff_eq] at e
    refine ⟨(a,b,c),hl,?_⟩
    intro i hi
    rcases hi with rfl|rfl|rfl
    · exact e.1.1
    · exact e.1.2
    · exact e.2
  rintro ⟨⟨a,b,c⟩,hl,go⟩
  refine ⟨(a,b,c),hl,?_⟩
  simp only [Bool.and_eq_true,beq_iff_eq]
  exact ⟨⟨go a (.inl rfl),go b (.inr (.inl rfl))⟩,go c (.inr (.inr rfl))⟩

theorem won_iff (p : Plain) (x : Bool) :
    p.won x = true ↔ (translate p).Won x := line_iff p.owns x

theorem vacant_iff (v : Valid p) (i j : Sq) :
    p.spot i j=0 ↔ Triples.grid (translate p) i j := by
  change p.spot i j=0 ↔ p.spot i j≠1 ∧ p.spot i j≠2
  have := v.1 i j
  omega

theorem moves_spec (p : Plain) (m : Move) :
    m ∈ p.moves ↔ Triples.allows p.active m.1 ∧ p.spot m.1 m.2=0 := by
  rcases m with ⟨i,j⟩
  rw [Plain.moves]
  cases p.active <;> simp only [List.mem_flatMap,List.mem_map,List.mem_filter,
    squares,List.mem_finRange,beq_iff_eq,Prod.mk.injEq,List.mem_singleton,
    Triples.allows] <;> grind

theorem legal (v : Valid p) (m : Move) :
    m ∈ p.moves ↔ (translate p).moves m := by
  rw [moves_spec,vacant_iff v]
  rfl

theorem can_play (v : Valid p) :
    p.moves ≠ [] ↔ ∃ m, (translate p).moves m := by
  rw [Ne,List.eq_nil_iff_forall_not_mem]
  simp only [legal v,Classical.not_forall,Classical.not_not]

theorem valid_play (v : Valid p) (x : Bool) (m : Move) : Valid (p.play x m) := by
  have ch : color x ≤ 2 := by cases x <;> decide
  constructor
  · intro i j
    simp only [Plain.play]
    split
    · exact ch
    exact v.1 i j
  intro i
  simp only [Plain.play]
  split
  · exact v.2 i
  split
  · exact ch
  decide

theorem next_mark (h : m ∈ p.moves) (x y : Bool) (i j : Sq) :
    (p.play x m).spot i j=color y ↔
      p.spot i j=color y ∨ (y=x ∧ i=m.1 ∧ j=m.2) := by
  have free := ((moves_spec p m).mp h).2
  simp only [Plain.play]
  cases y <;> cases x <;> simp only [color,ite_true,Bool.false_eq_true,ite_false] <;> grind

theorem destination (v : Valid p) (x : Bool) :
    (p.play x m).active =
      Triples.aim (Triples.erase (Triples.grid (translate p)) m.1 m.2) m.2 := by
  let q := p.play x m
  have none_iff :
      (squares.filter (fun j => q.spot m.2 j == 0)).isEmpty = true ↔
        Triples.emptyRow (Triples.erase (Triples.grid (translate p)) m.1 m.2) m.2 := by
    rw [List.isEmpty_iff,List.eq_nil_iff_forall_not_mem]
    apply forall_congr'
    intro j
    simp only [List.mem_filter, squares,List.mem_finRange,true_and,beq_iff_eq,
      Triples.erase,← vacant_iff v,q,Plain.play]
    cases x <;> simp only [color,ite_true,Bool.false_eq_true,ite_false] <;> grind
  change (if (squares.filter (fun j => q.spot m.2 j == 0)).isEmpty then none else some m.2)
    = _
  rw [Triples.aim]
  simp only [none_iff]

theorem assign (x y : Bool) (i f : Sq) (o : Nat) (vo : o≤2) (w : Sq → Nat) :
    (if i≠f ∨ o≠0 then o else if aligns (fun j => w j == color x) then color x else 0)
       = color y ↔
      o=color y ∨ (y=x ∧ i=f ∧ o≠color (!y) ∧ Triples.HitLine (fun j => w j=color y)) := by
  rw [← line_iff]
  cases x <;> cases y <;> simp [color] <;> split <;> grind

theorem next_owner (v : Valid p) (h : m ∈ p.moves) (x y : Bool) (i : Sq) :
    (p.play x m).owns i=color y ↔ ((translate p).play x m).owner y i := by
  have e : (fun j => (p.play x m).spot i j=color y) =
      (fun j => p.spot i j=color y ∨ (y=x ∧ i=m.1 ∧ j=m.2)) :=
    funext fun j => propext (next_mark h x y i j)
  have step := assign x y i m.1 _ (v.2 i) ((p.play x m).spot i)
  rw [e] at step
  exact step

theorem commutes (v : Valid p) (h : m ∈ p.moves) (x : Bool) :
    translate (p.play x m) = (translate p).play x m := by
  apply (Eq.mpr (Triples.Position.mk.injEq ..))
  exact ⟨funext fun y => funext fun i => funext fun j => propext (next_mark h x y i j),
    funext fun y => funext fun i => propext (next_owner v h x y i),destination v x⟩

theorem same_game (n : Nat) (x : Bool) (v : Valid p) :
    Can n x p ↔ Triples.Force n x (translate p) := by
  induction n generalizing p x with
  | zero => exact won_iff p true
  | succ n ih =>
    have absent : p.won false = false ↔ ¬(translate p).Won false := by
      rw [← won_iff]
      cases p.won false <;> decide
    rw [Can,Triples.Force,won_iff,absent,can_play v]
    apply or_congr_right
    apply and_congr_right
    intro _
    apply and_congr_right
    intro _
    cases x
    · simp only [Bool.false_eq_true,↓reduceIte,← legal v]
      apply forall_congr'
      intro m
      apply forall_congr'
      intro h
      rw [ih _ (valid_play v false m),commutes v h]
    · simp only [↓reduceIte,← legal v]
      apply exists_congr
      intro m
      apply and_congr_right
      intro h
      rw [ih _ (valid_play v true m),commutes v h]

theorem valid_start : Valid start := ⟨fun _ _ => by change 0 ≤ 2; decide,fun _ => by change 0 ≤ 2; decide⟩

theorem initial : translate start = Triples.empty := by
  apply (Eq.mpr (Triples.Position.mk.injEq ..))
  exact ⟨funext fun x => funext fun _ => funext fun _ =>
    propext (by cases x <;> simp [start,color]),funext fun x => funext fun _ =>
    propext (by cases x <;> simp [start,color]),rfl⟩

theorem open_move (m : Move) : m ∈ start.moves :=
  (moves_spec _ m).mpr ⟨Or.inl rfl,rfl⟩

theorem after_opening (m : Move) (n : Nat) :
    Can n false (start.play true m) ↔
      Triples.Force n false ((Triples.empty : Triples.Position Sq).play true m) := by
  rw [same_game _ _ (valid_play valid_start true m),commutes valid_start (open_move m),initial]

/-- Re-derive the standard nine-point statement using only the
abstract strategy proof, for every horizon. -/
theorem plain_time (n : Nat) : Can n true start ↔ 43≤n := by
  rw [same_game _ _ valid_start,initial]
  have result := Triples.Nine.nine.1
  exact ⟨fun win => Nat.le_of_not_gt fun early => result.2 _ early win,
    fun enough => result.1.more enough⟩

/-- n is the budget left after a single mark. No opening except the
double centre can force a win even when 44 further plies are allowed. -/
theorem opening_cutoff (m : Move) (n : Nat) (le : n ≤ 44) :
    Can n false (start.play true m) ↔ m=(4,4) ∧ 42≤n := by
  rw [after_opening]
  constructor
  · intro win
    have centre := (Triples.Nine.by45 m).mp (win.more le)
    have legal0 : (Triples.empty : Triples.Position Sq).moves m := by
      rw [← initial]
      exact (legal valid_start m).mp (open_move m)
    have whole := Triples.take_step (Triples.empty_safe false) legal0 win
    exact ⟨centre,Nat.le_of_not_gt fun fast =>
      Triples.Nine.nine.1.2 (n+1) (by omega) whole⟩
  rintro ⟨eq,ok⟩
  have play := (Triples.Nine.nine.2 m).mpr eq
  exact Triples.Force.more play ok

theorem packed_cutoff (m : Move) (n : Nat) (le : n ≤ 44) :
    Force n false (empty.play true m) ↔ m=(4,4) ∧ 42≤n := by
  have legal0 : m ∈ empty.moves := by
    rw [← view_moves,view_start]
    exact open_move m
  rw [plain_equiv,view_play legal0,view_start,opening_cutoff m n le]

#print axioms same_game
#print axioms plain_time
#print axioms opening_cutoff
#print axioms packed_cutoff

end
end UT3.Agreement
