import UT3.Bound

/-! A second statement of the rules without any packed representation,
precomputed tables, cost test, caches, or certificate input.

`spot f j` and `owns f` are ordinary functions with values 0, 1 and 2
on reachable positions. The Boolean turn is true for X, false for O.
A capture takes effect before the next player chooses a move. -/
namespace UT3

structure Plain where
  spot : Sq → Sq → Nat
  owns : Sq → Nat
  active : Option Sq

def start : Plain := ⟨fun _ _ => 0, fun _ => 0, none⟩

def Plain.won (b : Plain) (x : Bool) :=
  aligns (fun f => b.owns f == color x)

def Plain.moves (b : Plain) : List Move :=
  let fs := match b.active with
    | none => squares
    | some f => [f]
  fs.flatMap fun f => (squares.filter fun j => b.spot f j == 0).map fun j => (f,j)

def Plain.play (b : Plain) (x : Bool) (m : Move) : Plain :=
  let next := fun i j => if i = m.1 ∧ j = m.2 then color x else b.spot i j
  let own := fun i =>
    if i ≠ m.1 ∨ b.owns i ≠ 0 then b.owns i
    else if aligns (fun j => next i j == color x) then color x else 0
  let toPlay := if (squares.filter (fun j => next m.2 j == 0)).isEmpty
                then none else some m.2
  ⟨next, own, toPlay⟩

def Can : Nat → Bool → Plain → Prop
  | 0, _, b => b.won true = true
  | n+1, x, b =>
    b.won true = true ∨
    (b.won false = false ∧ b.moves ≠ [] ∧
      if x then ∃ m ∈ b.moves, Can n false (b.play true m)
           else ∀ m ∈ b.moves, Can n true (b.play false m))

def view (b : Board) : Plain :=
  ⟨fun i j => digit (b.atF i) j, fun i => owner (b.atF i), b.active⟩

theorem view_start : view empty = start := by
  have d : ∀ i j : Sq, digit (empty.atF i) j = 0 := by decide
  have o : ∀ i : Sq, owner (empty.atF i) = 0 := by decide
  simp only [view,start,d,o]
  rfl

theorem view_moves (b : Board) : (view b).moves = b.moves := by
  simp only [view, Plain.moves, Board.moves, Board.fields, vacant_eq, holes]
  rfl

theorem view_won (b : Board) (x : Bool) : (view b).won x = b.won x := rfl

theorem cells_after {b : Board} {m : Move} (hm : m ∈ b.moves) (x : Bool) (i j : Sq) :
    digit ((b.play x m).atF i) j =
      if i = m.1 ∧ j = m.2 then color x else digit (b.atF i) j := by
  by_cases e : i = m.1
  · subst i
    simpa [Board.play,Board.atF,updateDigit] using
      (put_spec _ x _ (legal_parts hm).2).1 j
  · have ne : m.1.val ≠ i.val := fun k => e (Fin.ext k.symm)
    simp [Board.play,Board.atF,Vector.getElem_set_ne,ne,e]

theorem view_play {b : Board} {m : Move} (hm : m ∈ b.moves) (x : Bool) :
    view (b.play x m) = (view b).play x m := by
  unfold view Plain.play
  dsimp only
  congr 1
  · funext i j
    exact cells_after hm x i j
  · funext i
    by_cases e : i = m.1
    · subst i
      have h := (put_spec _ x _ (legal_parts hm).2).2
      simp [Board.play, Board.atF, updatedOwner, updateDigit, bne_iff_ne] at h ⊢
      exact h
    · have ne : m.1.val ≠ i.val := fun k => e (Fin.ext k.symm)
      simp [Board.play,Board.atF,Vector.getElem_set_ne,ne,e]
  · change (if (vacant ((b.play x m).atF m.2)).isEmpty then none else some m.2) = _
    simp only [vacant_eq,holes,cells_after hm]

theorem plain_equiv (n : Nat) (x : Bool) (b : Board) :
    Force n x b ↔ Can n x (view b) := by
  induction n generalizing x b with
  | zero => rfl
  | succ n ih =>
    rw [Force, Can, view_won, view_won, view_moves]
    apply or_congr_right
    apply and_congr_right
    intro _
    apply and_congr_right
    intro _
    cases x
    · simp only [Bool.false_eq_true, ↓reduceIte]
      apply forall_congr'
      intro m
      apply forall_congr'
      intro h
      rw [ih, view_play h]
    · simp only [↓reduceIte]
      apply exists_congr
      intro m
      apply and_congr_right
      intro h
      rw [ih, view_play h]

end UT3
