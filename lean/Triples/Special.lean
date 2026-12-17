import Triples.Exchange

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

namespace Attack

variable {u : Position Sq} {a b c d f i j k p q : Sq} {R S : SetV Sq} {P Q : Prop}
    {h t : Nat}

theorem PositionOK.special (w : PositionOK u a b d b R S P Q)
    (s : Strong a b d h) (blocked : emptyRow (grid u) a)
    (choice : j=a ∧ P ∨ j=d ∧ Q) :
    Turn u a b d b j (liveExits R S P Q) := by
  have ab := s.distinct.1
  have ad := s.distinct.2.1
  have bd := s.distinct.2.2
  let v := u.play false (b,j)
  let q := if P ∧ Q then b else d
  let z := v.play true (d,q)
  let P' := P ∧ j≠a
  let Q' := Q ∧ j≠d
  have free : grid v d q := by
    unfold v
    rw [grid_play']
    refine ⟨(w.gridD q).mpr ?_,by grind⟩
    unfold q far
    grind
  have can : v.moves (d,q) := by
    refine ⟨?_,free⟩
    rw [next_active]
    rcases choice with ⟨rfl,_⟩|⟨rfl,_⟩
    · left
      apply aim_empty
      intro k arc
      rw [grid_play'] at arc
      exact blocked k arc.1
    exact .inr (aim_open free)
  have shape : grid z = erase (erase (grid u) b j) d q := by
    unfold z v
    rw [grid_play',grid_play']
  have notO : ¬v.owner false d := w.still _ _ ⟨Ne.symm ad,Ne.symm bd⟩
  have xa : z.mark true d a := .inl (.inl w.da)
  have xb : z.mark true d b := by
    by_cases both : P ∧ Q
    · exact .inr ⟨rfl,rfl,by simp [q,both]⟩
    exact .inl (.inl (w.db both))
  refine ⟨d,q,R,S,P',Q',can,?_,?_⟩
  · refine ⟨next_active _ _ _ _,?_,?_,?_,?_,xa,fun _ => xb,?_,w.inB,w.inD,?_,?_⟩
    · have sub : ∀ i, R i → S i := fun i hit => w.waiting (by grind) i (w.inB i hit)
      unfold phase q P' Q'
      grind
    · intro i
      rw [shape]
      have old := w.gridB i
      have hit := w.inB i
      unfold outer others at hit
      unfold home at old ⊢
      unfold erase P' Q'
      grind
    · intro i
      rw [shape]
      have old := w.gridD i
      have hit := w.inD i
      unfold outer others at hit
      unfold far at old ⊢
      unfold erase P' Q' q
      split <;> grind
    · intro i other
      have h := w.still j i other
      rw [owner_after]
      exact fun a => a.elim h (fun t => nomatch t.1)
    · intro noP noQ
      have done : q=d := by
        unfold P' at noP
        unfold Q' at noQ
        unfold q
        grind
      have xd : z.mark true d d := .inr ⟨rfl,rfl,done.symm⟩
      exact .inr ⟨rfl,rfl,notO,s.hit xa xb xd⟩
    · exact fun _ => w.waiting (by grind)
    · intro i hi
      exact keep_outer (w.outside _ hi) hi.1.2 hi.2 j q
  · have one : bit P' + bit Q' + 1 = bit P + bit Q := by
      unfold P' Q' bit
      grind
    unfold liveExits
    omega

theorem PositionOK.complete (w : PositionOK u a b d f R S P Q)
    (s : Strong a b d h) (limit : h ≤ Dim) (blocked : emptyRow (grid u) a)
    (enough : liveExits R S P Q + h ≤ Dim + t) : Force (2*t) false u := by
  induction t generalizing u f R S P Q with
  | zero => exact w.done s enough
  | succ t ih =>
    by_cases ready : liveExits R S P Q + h ≤ Dim
    · exact Force.won (w.done s ready) _ _
    obtain ⟨j,free⟩ := w.available (Nat.gt_of_not_le ready) limit
    have active := w.aim.trans (aim_open free)
    rw [Nat.mul_succ]
    apply all_replies (clear _ _ w.safe) ⟨(f,j),.inr active,free⟩
    rintro i k ⟨ok,legal⟩
    change allows u.active i at ok
    rw [active,allows_some] at ok
    subst i
    change grid u f k at legal
    have turn : Turn u a b d f k (liveExits R S P Q) := by
      rcases w.active with ⟨rfl,_⟩|⟨rfl,noP,noQ,_⟩
      · rcases (w.gridB k).mp legal with ord|spec
        · exact w.ordinary s (w.inB _ ord) (.inl ⟨rfl,ord⟩)
        exact w.special s blocked spec
      · have ord : S k := by
          have z := (w.gridD k).mp legal
          unfold far at z
          grind
        exact w.ordinary s (w.inD _ ord) (.inr ⟨rfl,ord⟩)
    obtain ⟨i,q,R',S',P',Q',move,next,count⟩ := turn
    apply take_step (clear _ _ (w.still k)) move
    apply ih next
    · intro p bad
      rw [grid_play',grid_play'] at bad
      exact blocked p bad.1.1
    · omega

end Attack

end
end Triples
