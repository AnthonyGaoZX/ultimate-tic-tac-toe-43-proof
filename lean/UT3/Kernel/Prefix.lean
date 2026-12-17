import UT3.Kernel.FarStart

/-! Physical histories in the centre opening. No table of ordered or unordered openings. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Prefix
open Attack

variable {a b c d i j k p q : Sq} {x : Bool} {m n : Nat} {U W P : Sites} {v : Profile}
    {e : Grid} {g : Option Sq} {u : Board} {path : List Sq}


def centre : List Sq → Board
  | [] => empty.play true (4,4)
  | j::js => ((centre js).play false (4,j)).play true (j,4)

def used (js : List Sq) : Sites := fun i => i ∈ js
def beforeX (js : List Sq) (j : Sq) := (centre js).play false (4,j)
def answerAt (js : List Sq) (j : Sq) := if js.length=7 then j else (4 : Sq)

structure Standard (u : Board) (P : Sites) : Prop where
  frame : Frame u 4 P
  launch : Launch (view u) P

theorem view_slots (u : Board) : slots (view u) = grid u := by
  apply grid_eq
  intro i j
  exact (grid_iff _ _ _).symm

theorem send (s : Frame u a P)
    (ja : j≠a) (nj : ¬P j) :
    (a,j) ∈ u.moves ∧ Sent (u.play false (a,j)) a P j ∧
      (Far.lineOf (expand P j) → charge (u.play false (a,j)) a = 32) := by
  have open1 : grid u a j := by rw [s.layout]; simp [blankNet,ja,nj]
  have allow : allows u.active a := .inr (s.active.trans (aim_open open1))
  have leg := (move_iff _ _ _).mpr ⟨allow,open1⟩
  let w := u.play false (a,j)
  have layout : grid w = track a P j := by
    rw [show w = _ from rfl,grid_play leg false,s.layout]
    apply grid_eq
    unfold erase blankNet track
    grind
  have marks (i) (hi : expand P j i) : digit (w.atF a) i = 2 := by
    unfold w
    rw [cells_after leg]
    rcases hi with old|same
    · simp [s.marks i old,color]
    · simp [same,color]
  refine ⟨leg,⟨layout,?_,?_,marks⟩,?_⟩
  · have empty : grid w j j := by rw [layout]; simp [track,ja]
    exact (next_active u false a j).trans (aim_open empty)
  · intro i
    have low := cost_step leg false i
    simp at low
    obtain ⟨x,y⟩ := s.gap i
    exact ⟨Nat.le_trans x low,fun p q => Nat.le_trans (y p q) low⟩
  · rintro ⟨l,hl,whole⟩
    apply own_if_line leg (s.gap a).1
    apply List.any_eq_true.mpr
    have m1 := marks l.1 (whole _ (Or.inl rfl))
    have m2 := marks l.2.1 (whole _ (Or.inr (.inl rfl)))
    have m3 := marks l.2.2 (whole _ (Or.inr (.inr rfl)))
    refine ⟨l,hl,?_⟩
    change ((digit (w.atF a) l.1 == 2) && (digit (w.atF a) l.2.1 == 2) &&
      (digit (w.atF a) l.2.2 == 2)) = true
    simp [m1,m2,m3]


theorem playO (fr : Standard u P) (j4 : j≠4) (fresh : ¬P j) :
    (4,j) ∈ u.moves ∧ Sent (u.play false (4,j)) 4 P j ∧
    (Far.lineOf (expand P j) → charge (u.play false (4,j)) 4 = 32) ∧
    (∀ k, (j,k) ∈ (u.play false (4,j)).moves) := by
  obtain ⟨legalO,s,taken⟩ := send fr.frame j4 fresh
  refine ⟨legalO,s,taken,?_⟩
  intro k
  rw [move_iff,s.active,s.layout]
  exact ⟨.inr rfl,by simp [track,j4,fresh]⟩

theorem first : Standard (empty.play true (4,4)) vacantSet := by
  refine ⟨Far.initial_frame 4,?_⟩
  rw [view_play (Far.opening_legal 4 4),view_start]
  change Launch (putX start 4 4) vacantSet
  refine ⟨?_,by simp [vacantSet],?_,by simp [vacantSet]⟩
  · rw [x_slot]
    apply grid_eq
    simp [slots,start,erase,blankNet,vacantSet]
  intro i hi
  exact x_clear (Or.inl rfl)

theorem follow (fr : Standard u P) (j4 : j≠4) (fresh : ¬P j) :
    Standard ((u.play false (4,j)).play true (j,4)) (expand P j) := by
  obtain ⟨leg,s,_,all⟩ := playO fr j4 fresh
  refine ⟨s.back j4 fresh (all 4),?_⟩
  rw [view_play (all 4),view_play leg]
  exact fr.launch.again ((fr.launch.at4 _).mpr ⟨j4,fresh⟩)

theorem path_standard (nd : path.Nodup) (nc : 4∉path) :
    Standard (centre path) (used path) ∧ size (used path) = path.length := by
  induction path with
  | nil =>
    have eq : used [] = vacantSet := by funext i; simp [used,vacantSet]
    rw [eq]
    exact ⟨first,size_none⟩
  | cons j js ih =>
    have h := List.nodup_cons.mp nd
    simp [List.mem_cons] at nc
    obtain ⟨fr,num⟩ := ih h.2 nc.2
    have fresh : ¬used js j := h.1
    have eq : used (j::js) = expand (used js) j := by
      funext i
      simp [used,expand,or_comm]
    rw [eq]
    exact ⟨follow fr (Ne.symm nc.1) fresh,(insert_eq fresh).trans (by rw [num]; rfl)⟩

theorem line7 (nc : ¬P 4) (large : 7 ≤ size P) : Far.lineOf P := by
  apply Classical.byContradiction
  intro avoid
  obtain ⟨x,hx,mx⟩ : ∃ x, (x=0 ∨ x=1 ∨ x=2) ∧ ¬ P x := by
    apply Classical.byContradiction
    intro bad
    exact avoid ⟨(0,1,2),by simp [lines],by unfold touches; simp; grind⟩
  obtain ⟨y,hy,my⟩ : ∃ y, (y=6 ∨ y=7 ∨ y=8) ∧ ¬ P y := by
    apply Classical.byContradiction
    intro bad
    exact avoid ⟨(6,7,8),by simp [lines],by unfold touches; simp; grind⟩
  have dif : different 4 x y := by unfold different; grind
  have le := size_mono (S:=P) (T:=outer 4 x y) (by unfold outer others; grind)
  rw [num_outer dif] at le
  omega

theorem open7 (fr : Standard u P) (j4 : j≠4) (fresh : ¬P j) (num : size P = 7) :
    Sent (u.play false (4,j)) 4 (others 4 j) j ∧ charge (u.play false (4,j)) 4 = 32 := by
  have eq : P = others 4 j :=
    funext fun i => propext (all_seven fr.launch.miss4 j4 fresh num i)
  obtain ⟨_,s,taken,_⟩ := playO fr j4 fresh
  have hi : 7 ≤ size (expand P j) := Nat.le_trans (Nat.le_of_eq num.symm)
    (size_mono (fun _ h => .inl h))
  have line := line7 (P:=expand P j) (fun z => Or.elim z fr.launch.miss4 (Ne.symm j4)) hi
  exact ⟨eq ▸ s,taken line⟩

theorem no26 (fr : Standard u P) (j4 : j≠4) (fresh : ¬P j) (num : size P = 7) :
    ¬Force 26 true (u.play false (4,j)) := by
  obtain ⟨s,locked⟩ := open7 fr j4 fresh num
  intro h
  have race := extract (n:=13) h
  rw [s.layout,s.active] at race
  obtain ⟨v,⟨l,hl,needed⟩,no⟩ := last_start (Ne.symm j4) (.inl rfl) _ race
  apply no l hl
  intro i hi
  obtain ⟨lo,high⟩ := needed i hi
  have ne : i≠4 := by intro e; subst i; omega
  obtain ⟨base,extra⟩ := s.gap i
  exact ⟨ne,Nat.le_trans base lo,fun np => Nat.le_trans (extra ne np) lo⟩

theorem upperMove (fr : Standard u P) (j4 : j≠4) (fresh : ¬P j)
    (le : size P≤7) (cnt : n + size P = 20) :
    Force (2*n) false ((u.play false (4,j)).play true (j,if size P=7 then j else 4)) := by
  obtain ⟨leg,_,_,all⟩ := playO fr j4 fresh
  rw [plain_equiv,view_play (all _),view_play leg]
  have m : slots (view u) 4 j := (fr.launch.at4 _).mpr ⟨j4,fresh⟩
  by_cases eq : size P=7
  · obtain ⟨d,opp⟩ := axis j j4
    rw [ite_eq_left eq]
    apply pre opp (fr.launch.last m opp eq) arrived
    rw [num_pair opp.1.2.1,opp.ordinary6]
    omega
  rw [ite_eq_right eq]
  have more : size (expand P j) = size P+1 := insert_eq fresh
  exact launch (fr.launch.again m) arrived (by omega) (by omega)

theorem upperBefore (fr : Standard u P) (j4 : j≠4) (fresh : ¬P j)
    (le : size P≤7) (cnt : n + size P = 20) :
    Force (2*n+1) true (u.play false (4,j)) := by
  have high : Force (2*(n+1)) false u := by
    rw [plain_equiv]
    have act : Active (view u) 4 := by
      unfold Active
      rw [view_slots]
      exact fr.frame.active
    exact launch fr.launch act (by omega) le
  have safe := no_x_win (u:=u) fun i => Nat.le_trans (by decide : 1≤2) (fr.frame.gap i).1
  have leg := (playO fr j4 fresh).1
  have valid := (move_iff _ _ _).mp leg
  rw [Nat.mul_succ] at high
  exact force_send high safe valid.1 valid.2

/-- Sufficient conditions for the elementary two-field defence. -/
def Easy (P : Sites) (j : Sq) :=
  size P ≤ 1 ∨ Far.lineOf (expand P j) ∨ 6 ≤ size P

theorem only (fr : Standard u P) (j4 : j≠4) (fresh : ¬P j) (le : size P≤7)
    (cnt : n + size P = 20) (easy : Easy P j) :
    Force (2*n) false ((u.play false (4,j)).play true (j,k)) ↔
      k=(if size P=7 then j else 4) := by
  constructor
  · intro h
    have next := h.mono
    obtain ⟨_,s,claim,all⟩ := playO fr j4 fresh
    by_cases eq : size P=7
    · obtain ⟨sp,taken⟩ := open7 fr j4 fresh eq
      have : n=13 := by omega
      subst n
      rw [ite_eq_left eq]
      exact Far.last_move (Ne.symm j4) sp (by omega) (all _) next
    rw [ite_eq_right eq]
    apply Classical.byContradiction
    intro bad
    have good : size P ≤ 1 ∨ n < charge (u.play false (4,j)) 4 := by
      rcases easy with tiny|line|six
      · exact .inl tiny
      · rw [claim line]; omega
      have large : size (expand P j) = size P + 1 := insert_eq fresh
      have nc : ¬expand P j 4 := fun z => Or.elim z fr.launch.miss4 (Ne.symm j4)
      have line := line7 nc (by omega)
      rw [claim line]
      omega
    exact s.exclude fr.launch.miss4 j4 fresh good (by omega) (by omega) bad (all _) next
  rintro rfl
  exact upperMove fr j4 fresh le cnt

theorem at16 (nd : path.Nodup) (nc : 4∉path) (len : path.length=7)
    (j4 : j≠4) (fresh : j∉path) :
    let w := beforeX path j
    Force 27 true w ∧ (∀ n<27, ¬Force n true w) ∧
      ∀ k, Force 26 false (w.play true (j,k)) ↔ k=j := by
  obtain ⟨fr,num⟩ := path_standard nd nc
  have eq := num.trans len
  have un : ¬ used path j := fresh
  refine ⟨upperBefore (n:=13) fr j4 un (by omega) (by omega),?_,?_⟩
  · intro n lt earlier
    exact no26 fr j4 un eq (earlier.weaken (by omega))
  intro k
  simpa only [beforeX,show (2:Nat)*13=26 from rfl,ite_eq_left eq] using
    (only (n:=13) (k:=k) fr j4 un (by omega) (by omega) (.inr (.inr (by omega))))

theorem response (nd : path.Nodup) (nc : 4∉path) (le : path.length ≤ 7)
    (j4 : j≠4) (fresh : j∉path)
    (easy : path.length ≤ 1 ∨ Far.lineOf (expand (used path) j) ∨ 6 ≤ path.length) :
    ∀ k : Sq,
      ((j,k) ∈ (beforeX path j).moves ∧
        Force (40-2*path.length) false ((beforeX path j).play true (j,k))) ↔
      k=answerAt path j := by
  obtain ⟨fr,num⟩ := path_standard nd nc
  have leg := (playO fr j4 (show ¬used path j from fresh)).2.2.2
  intro k
  have h := only (n:=20-path.length) (k:=k) fr j4 fresh (by omega) (by omega)
    (by unfold Easy; rw [num]; exact easy)
  rw [show 2 * (20 - path.length) = 40-2*path.length by omega,num] at h
  exact ⟨fun y => h.mp y.2,fun y => ⟨leg _,h.mpr y⟩⟩

#print axioms at16
#print axioms response

end Prefix
end
end UT3.Kernel
