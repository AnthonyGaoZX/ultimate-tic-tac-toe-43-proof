import UT3.Kernel.Repeat

/-! After four returns the only demanding failure goes into a field in P. No two hot fields then lie on a line with b. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Center
open Prefix

variable {a b c d f i j k p q r : Sq} {m n : Nat} {T I W P M U S D : Sites} {v : Profile}
    {e w : Grid} {g : Option Sq} {B : Goal} {u : Board} {path : List Sq}


open Rim

def freshSet (P : Sites) (j : Sq) : Sites := fun i => ¬P i ∧ i≠j

theorem stable (s : Sent u a P j) (pa : ¬P a) (pj : ¬P j) (ja : j≠a)
    (jb : j≠b) (col : through a b k) (ck : freshSet P j k)
    (cap : size (without P b)≤3)
    (degree : 3 ≤ size (without P b) → ∀ i, size (Ring.danger a b k (freshSet P j) i) ≤ 1)
    (leg : (j,b) ∈ u.moves) (limit : n+size P≤20) :
    ¬Force (2*n+1) false (u.play true (j,b)) := by
  have ab := col.1
  obtain ⟨twin,cost0⟩ := away_ok (A:=False) ab pa pj ja (by grind) (by simp) (.inr ⟨jb,rfl⟩)
  have small : size (Ring.hot a b (freshSet P j)) ≤4 := by
    have old : ¬without P b j := fun t => pj t.1
    have num := insert_eq old
    apply Nat.le_trans (m:=size (expand (without P b) j))
    · apply size_mono
      unfold Ring.hot freshSet others expand without
      grind
    unfold expand
    omega
  have count : size (extra (after a P j b b) a b) ≤ size (without P b) := by
    apply size_mono
    unfold extra fromZ after away erase track without others
    grind
  have safe : Defend n (away a P j b) (aim (away a P j b) b)
      (Delay a b (fun i => ¬P i ∧ i≠j)) := by
    intro B O
    have move : away a P j b b b := by unfold away erase track;grind
    exact Ring.repeatHub twin col ck small (by omega) (fun m => degree (by omega))
      (by omega) B (O.next move twin.open)
  intro hx
  have cost (i : Sq) : 1 ≤ charge (u.play true (j,b)) i ∧
      (i≠a → 2 ≤ charge (u.play true (j,b)) i ∧
        ((¬P i ∧ i≠j) → 3 ≤ charge (u.play true (j,b)) i)) := by
    have low := cost_step leg true i
    simp at low
    by_cases same : i=j
    · subst i
      have := (s.gap j).2 ja pj
      simp at low
      grind
    obtain ⟨lo,extra⟩ := s.gap i
    simp [same] at low
    grind
  have O := no_force_first hx (no_x_win (fun i => (cost i).1))
  rw [next_active,grid_play leg,s.layout] at O
  obtain ⟨v,⟨l,hl,hit⟩,stop⟩ := safe _ O
  apply stop l hl
  intro i hi
  obtain ⟨lo,_⟩ := hit _ hi
  by_cases ia : i=a
  · exact .inl ia
  by_cases ib : i=b
  · exact .inr (.inl ib)
  obtain ⟨x,y⟩ := (cost i).2 ia
  exact .inr (.inr ⟨⟨ia,ib⟩,Nat.le_trans x lo,fun z => Nat.le_trans (y z) lo⟩)


theorem clean (pb : P b) (nl : ¬Far.lineOf (expand P j)) :
    ∀ i h, Ring.hot a b (freshSet P j) i →
      Ring.hot a b (freshSet P j) h → ¬through b i h := by
  intro i h ih hh line
  obtain ⟨bi,hb,hi,l,hl,x,y,z⟩ := line
  apply nl
  refine ⟨l,hl,?_⟩
  intro q t
  have iq : expand P j i := by unfold expand Ring.hot freshSet at *;grind
  have hq : expand P j h := by unfold expand Ring.hot freshSet at *;grind
  have bq : expand P j b := .inl pb
  unfold touches at *
  grind

theorem fourth (s : Sent u 4 P j) (pa : ¬P 4) (pj : ¬P j) (ja : j≠4)
    (four : size P=4) (nl : ¬Far.lineOf (expand P j)) (ne : b≠4)
    (leg : (j,b) ∈ u.moves) (limit : n+size P≤20) :
    ¬ Force (2*n+1) false (u.play true (j,b)) := by
  by_cases pb : P b
  · have jb : j≠b := by grind
    obtain ⟨k,col,_⟩ := opp ne
    by_cases ck : freshSet P j k
    · have := Attack.drop pb
      exact stable s pa pj ja jb col ck (by omega) (fun _ => Ring.single ck (clean pb nl))
        leg limit
    obtain ⟨well,_⟩ := real_wrong s ja pj leg
    apply well.noO
    rw [next_active,grid_play leg,s.layout]
    exact earlyKey col.1 pa pj ja jb col (by unfold freshSet at ck; grind) (by omega) limit
  exact handled s pa pj ja (by omega) nl ne leg limit (.inr (.inl ⟨four,pb⟩))

theorem response11 (nd : path.Nodup) (nc : 4∉path) (len : path.length=4)
    (j4 : j≠4) (freshj : j∉path) : ∀ b : Sq,
      ((j,b) ∈ (beforeX path j).moves ∧ Force 32 false ((beforeX path j).play true (j,b))) ↔
      b=4 := by
  obtain ⟨fr,num⟩ := path_standard nd nc
  have nj : ¬used path j := freshj
  obtain ⟨_,s,_,leg⟩ := playO fr j4 nj
  intro b
  constructor
  · rintro ⟨_,win⟩
    apply Classical.byContradiction
    intro bad
    by_cases line : Far.lineOf (expand (used path) j)
    · have h := (only (n:=16) (k:=b) fr j4 nj (by omega) (by omega) (.inr (.inl line))).mp win
      rw [ite_eq_right (show size (used path) ≠ 7 by omega)] at h
      exact bad h
    exact fourth s fr.launch.miss4 nj j4 (by omega) line bad (leg b)
      (by omega) (Force.mono (n:=2*16) win)
  rintro rfl
  have high := upperMove (n:=16) fr j4 nj (by omega) (by omega)
  rw [ite_eq_right (show size (used path) ≠ 7 by omega)] at high
  exact ⟨leg 4,high⟩


#print axioms response11
end Center
end
end UT3.Kernel
