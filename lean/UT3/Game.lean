import Init

/-! The open game on the physical board. No quotient by symmetry. -/
namespace UT3

abbrev Sq := Fin 9
abbrev Move := Sq × Sq
abbrev Tile := Fin 59049  -- ten ternary digits
abbrev Line := Sq × Sq × Sq

def lines : List Line :=
  [(0,1,2), (3,4,5), (6,7,8), (0,3,6), (1,4,7), (2,5,8), (0,4,8), (2,4,6)]

def squares : List Sq := List.finRange 9

def aligns (p : Sq → Bool) : Bool :=
  lines.any fun (a,b,c) => p a && p b && p c

-- The nine low trits are cells. The high trit is the first local winner.
def digit (z : Tile) (j : Sq) : Nat := z.val / (3^j.val) % 3
def owner (z : Tile) : Nat := z.val / 19683
def color (x : Bool) : Nat := if x then 1 else 2

def mark (z : Tile) (x : Bool) (j : Sq) : Tile :=
  let filled := Fin.ofNat 59049 (z.val + color x * 3^j.val)
  if owner z == 0 && aligns (fun i => digit filled i == color x)
  then Fin.ofNat 59049 (filled.val + color x * 19683)
  else filled

def holes (z : Tile) : List Sq := squares.filter fun j => digit z j == 0

-- Evaluate small-board functions by tables, with their defining equations.
def allHoles : Vector (List Sq) 59049 := Vector.ofFn holes
def allMarks : Vector (Vector (Tile × Tile) 9) 59049 :=
  Vector.ofFn fun z => Vector.ofFn fun j => (mark z true j, mark z false j)

opaque infoHoles : {f : Tile → List Sq // ∀ z, f z = holes z} :=
  ⟨fun z => allHoles[z.val], by intro z; simp [allHoles]⟩

opaque infoMarks : {f : Tile → Bool → Sq → Tile // ∀ z x j, f z x j = mark z x j} :=
  ⟨fun z x j =>
    let pair := allMarks[z.val][j.val]
    if x then pair.1 else pair.2, by
      intro z x j
      cases x <;> simp [allMarks]⟩

def vacant := infoHoles.val
def put := infoMarks.val

theorem vacant_eq (z : Tile) : vacant z = holes z := infoHoles.property z

theorem put_eq (z : Tile) (x : Bool) (j : Sq) : put z x j = mark z x j :=
  infoMarks.property z x j

structure Board where
  tiles : Vector Tile 9
  active : Option Sq
  deriving DecidableEq, Inhabited

def empty : Board := ⟨Vector.replicate 9 0, none⟩

def Board.atF (b : Board) (i : Sq) : Tile := b.tiles[i.val]

def Board.won (b : Board) (x : Bool) : Bool :=
  aligns fun i => owner (b.atF i) == color x

def Board.fields (b : Board) : List Sq :=
  match b.active with
  | none => squares
  | some i => [i]

def Board.moves (b : Board) : List Move :=
  b.fields.flatMap fun i => (vacant (b.atF i)).map fun j => (i,j)

def Board.play (b : Board) (x : Bool) (m : Move) : Board :=
  let i := m.1
  let j := m.2
  let v := b.tiles.set i.val (put (b.atF i) x j)
  ⟨v, if (vacant v[j.val]).isEmpty then none else some j⟩

/-- X can force a win within the next n plies. A full board with no
winner is a draw. The player to act is X iff x is true. -/
def Force : Nat → Bool → Board → Prop
  | 0, _, b => b.won true = true
  | n+1, x, b =>
    b.won true = true ∨
    (b.won false = false ∧ b.moves ≠ [] ∧
      if x then ∃ m ∈ b.moves, Force n false (b.play true m)
           else ∀ m ∈ b.moves, Force n true (b.play false m))

theorem Force.mono {n : Nat} {x : Bool} {b : Board} (h : Force n x b) :
    Force (n+1) x b := by
  induction n generalizing b x with
  | zero => exact Or.inl h
  | succ n ih =>
    rw [Force] at h ⊢
    rcases h with h | ⟨ho,hm,h⟩
    · exact Or.inl h
    right
    refine ⟨ho,hm,?_⟩
    cases x
    · exact fun m mem => ih (h m mem)
    · obtain ⟨m,mem,hw⟩ := h
      exact ⟨m,mem,ih hw⟩

theorem Force.weaken {m n : Nat} {x : Bool} {b : Board}
    (h : Force m x b) (hle : m ≤ n) : Force n x b := by
  induction hle with
  | refl => exact h
  | step _ ih => exact ih.mono

/-- Winning deadline, counted in individual marks from the empty board. -/
def Exact (t : Nat) : Prop :=
  Force t true empty ∧ ∀ n < t, ¬Force n true empty

end UT3
