import Triples.Tail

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

variable {u : Position Sq} {n : Nat} {a b j k : Sq} {P : SetV Sq}
def blankNet (a : Sq) (P : Sites) : Grid :=
  fun i j => ¬(i=a ∧ (j=a ∨ P j)) ∧ ¬(P i ∧ j=a)

def Spaced (u : Board) (a : Sq) (P : Sites) :=
  ∀ i, 2 ≤ charge u i ∧ (i≠a → ¬P i → 3 ≤ charge u i)

structure Frame (u : Board) (a : Sq) (P : Sites) : Prop where
  layout : grid u = blankNet a P
  active : u.active = aim (grid u) a
  gap : Spaced u a P
  marks : ∀ i, P i → u.mark false a i

structure Sent (u : Board) (a : Sq) (P : Sites) (j : Sq) : Prop where
  layout : grid u = track a P j
  active : u.active = some j
  gap : Spaced u a P
  marks : ∀ i, expand P j i → u.mark false a i

theorem Frame.send (s : Frame u a P) (h : Force (2*n+1) false u)
    (ja : j≠a) (nj : ¬P j) :
    ∃ w, Sent w a P j ∧ Force (2*n) true w ∧
      ((∃ l ∈ lines, ∀ i, touches l i → expand P j i) → charge w a = Limit) := by
  have open1 : grid u a j := by rw [s.layout]; simp [blankNet,ja,nj]
  have allow : allows u.active a := .inr (s.active.trans (aim_open open1))
  have safe := no_x_win (u:=u) fun i => Nat.le_trans (by decide : 1 ≤ 2) (s.gap i).1
  have leg := (move_iff _ _ _).mpr ⟨allow,open1⟩
  let w := u.play false (a,j)
  have layout : grid w = track a P j := by
    rw [show w = _ from rfl,grid_play leg false,s.layout]
    apply grid_eq
    unfold erase blankNet track
    grind
  have marks (i) (hi : expand P j i) : w.mark false a i := by
    unfold w
    rw [mark_after]
    rcases hi with old|same
    · simp [s.marks i old]
    · simp [same]
  refine ⟨w,⟨layout,?_,?_,marks⟩,force_send h safe allow open1,?_⟩
  · have empty : grid w j j := by rw [layout]; simp [track,ja]
    exact (next_active u false a j).trans (aim_open empty)
  · intro i
    have low := cost_step leg false i
    simp at low
    obtain ⟨x,y⟩ := s.gap i
    exact ⟨Nat.le_trans x low,fun p q => Nat.le_trans (y p q) low⟩
  · rintro ⟨l,hl,whole⟩
    apply own_if_line leg (s.gap a).1
    exact ⟨l,hl,fun i hi => marks _ (whole _ hi)⟩

theorem Sent.back (s : Sent u a P j) (ja : j≠a) (pj : ¬P j)
    (leg : u.moves (j,a)) : Frame (u.play true (j,a)) a (expand P j) := by
  let w := u.play true (j,a)
  change Frame w a (expand P j)
  refine ⟨?_,next_active u true j a,?_,?_⟩
  · unfold w
    rw [grid_play leg,s.layout]
    apply grid_eq
    unfold erase track blankNet expand
    grind
  · intro i
    have low := cost_step leg true i
    simp only [and_true] at low
    obtain ⟨x,y⟩ := s.gap i
    by_cases e : i=j
    · subst i
      have z := y ja pj
      simp at low
      unfold w expand
      exact ⟨by omega,by simp⟩
    simp [e] at low
    exact ⟨Nat.le_trans x low,fun p q => Nat.le_trans (y p (fun pi => q (.inl pi))) low⟩
  · intro i hi
    unfold w
    rw [mark_after]
    simp [Ne.symm ja,s.marks i hi]

/-- This estimate covers deviations short
of the last exit once field a is blocked, and the first two departures. -/
theorem Sent.exclude (s : Sent u a P j) (pa : ¬P a) (ja : j≠a) (pj : ¬P j)
    (good : size P ≤ 1 ∨ n < charge u a) (time : n+size P≤3*Dim+3)
    (reg : j=k → size P<Dim+1) (ka : k≠a) (leg : u.moves (j,k))
    (hx : Force (2*n+1) false (u.play true (j,k))) : False := by
  have ok : Defend n (grid (u.play true (j,k))) (u.play true (j,k)).active
      (safePair a k (size P≤1) (fun x => ¬P x ∧ x≠j)) := by
    rw [next_active,grid_play leg,s.layout]
    exact deviation (Ne.symm ka) pa pj ja reg (fun h => h) time
  have cost (i : Sq) : 1 ≤ charge (u.play true (j,k)) i ∧
      (i≠a → 2 ≤ charge (u.play true (j,k)) i) := by
    have low := cost_step leg true i
    simp at low
    by_cases e : i=j
    · subst i
      have := (s.gap j).2 ja pj
      simp at low
      omega
    have := (s.gap i).1
    simp [e] at low
    omega
  obtain ⟨v,⟨l,hl,w⟩,safe⟩ := ok _ (no_force_first hx (no_x_win (fun i => (cost i).1)))
  apply safe l hl
  intro i hi
  obtain ⟨lo,hi'⟩ := w i hi
  by_cases ia : i=a
  · subst i
    have pay := cost_step leg true a
    simp [Ne.symm ja] at pay
    exact .inl ⟨rfl,by omega⟩
  by_cases ik : i=k
  · exact .inr (.inl ik)
  refine .inr (.inr ⟨⟨ia,ik⟩,Nat.le_trans ((cost _).2 ia) lo,?_⟩)
  rintro ⟨np,ij⟩
  have step := cost_step leg true i
  simp [ij] at step
  exact Nat.le_trans ((s.gap _).2 ia np) (Nat.le_trans step lo)

theorem Sent.returnOnly (s : Sent u a P j) (h : Force (2*(n+1)) true u)
    (pa : ¬P a) (ja : j≠a) (pj : ¬P j) (lt : size P<Dim+1)
    (good : size P ≤ 1 ∨ n < charge u a) (time : n+size P≤3*Dim+3) :
    ∃ w, Frame w a (expand P j) ∧ Force (2*n+1) false w := by
  rw [Nat.mul_succ] at h
  have safe := no_x_win (u:=u) fun i => Nat.le_trans (by decide : 1 ≤ 2) (s.gap i).1
  obtain ⟨i,k,hi,hg,hx⟩ := force_take h safe
  have leg := (move_iff _ _ _).mpr ⟨hi,hg⟩
  rw [s.active,allows_some] at hi
  subst i
  by_cases ka : k=a
  · subst k
    exact ⟨_,s.back ja pj leg,hx⟩
  exact (s.exclude pa ja pj good time (fun _ => lt) ka leg hx).elim

theorem Sent.must (s : Sent u a P j) (h : Force (2*(n+1)) true u)
    (pa : ¬P a) (ja : j≠a) (pj : ¬P j)
    (tiny : size P ≤ 1) (time : n+size P≤3*Dim+3) :
    ∃ w, Frame w a (expand P j) ∧ Force (2*n+1) false w :=
  s.returnOnly h pa ja pj (by omega) (.inl tiny) time


end
end Triples
