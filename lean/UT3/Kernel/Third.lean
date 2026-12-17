import UT3.Kernel.ThirdEdge

/-! All ways to deviate after three completed returns. From a fresh b play ba first. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Center
open Prefix

variable {a b c d f i j k p q r : Sq} {m n : Nat} {T I W P M U S D : Sites} {v : Profile}
    {e w : Grid} {g : Option Sq} {B : Goal} {u : Board} {path : List Sq}

theorem thirdFresh (s : Sent u a P j) (ab : a≠b) (pa : ¬P a) (pj : ¬P j) (ja : j≠a)
    (jb : j≠b) (pb : ¬P b) (col : through a b k) (kj : k≠j)
    (centre : a=4) (opp : b.val+k.val=8) (nl : ¬Far.lineOf (expand P j)) (ck : freshSet P j k) (leg : (j,b) ∈ u.moves)
    (limit : n+size P≤20) : ¬ Force (2*n+1) false (u.play true (j,b)) := by
  intro win
  obtain ⟨well,low⟩ := real_wrong s ja pj leg
  have rich : Rich (u.play true (j,b)) a b (freshSet P j) := by
    refine ⟨well,?_⟩
    intro p zp cp
    have bound := (s.gap p).2 zp.1 cp.1
    have change := cost_step leg true p
    have pj := cp.2
    simp [pj] at change
    omega
  have hot : noLine (Ring.hot a b (freshSet P j)) := by
    intro l hl hit
    apply nl
    refine ⟨l,hl,?_⟩
    intro p hp
    have := (hit p hp).2
    unfold freshSet at this
    unfold expand
    grind
  let v := u.play true (j,b)
  have ok : grid v b a := by
    unfold v
    rw [grid_play leg,s.layout]
    unfold erase track
    grind
  have ac : allows v.active b := .inr ((next_active u true j b).trans (aim_open ok))
  have goal := force_send win well.over ac ok
  have o := (move_iff v b a).mpr ⟨ac,ok⟩
  have afterO := rich.move (x:=false) o (by simp)
  have new : grid (v.play false (b,a)) = after a P j b a := by
    rw [grid_play o]
    unfold v
    rw [grid_play leg,s.layout]
    rfl
  have here : digit ((v.play false (b,a)).atF b) a = 2 := by
    rw [cells_after o];simp [color]
  have cb : 1 ≤ charge (v.play false (b,a)) b := by
    have d := cost_step o false b
    simp at d
    unfold v at *
    omega
  exact thirdBefore ab pa pj ja jb pb col kj centre opp ck hot afterO here cb new
    (next_active v false b a) limit goal


theorem third (s : Sent u 4 P j) (pa : ¬P 4) (pj : ¬P j) (ja : j≠4)
    (three : size P=3) (nl : ¬Far.lineOf (expand P j)) (ne : b≠4)
    (leg : (j,b) ∈ u.moves) (limit : n+size P≤20) :
    ¬ Force (2*n+1) false (u.play true (j,b)) := by
  obtain ⟨well,low⟩ := real_wrong s ja pj leg
  by_cases jb : j=b
  · subst j
    apply well.quiet (Nat.le_trans (by decide : 1≤2) low)
    rw [next_active,grid_play leg,s.layout]
    exact self (Ne.symm ne) pa pj (by omega) limit
  obtain ⟨k,col,eq⟩ := opp ne
  by_cases ck : freshSet P j k
  · by_cases pb : P b
    · have := Attack.drop pb
      exact stable s pa pj ja jb col ck (by omega) (fun h => by omega) leg limit
    exact thirdFresh s col.1 pa pj ja jb pb col ck.2 rfl eq nl ck leg limit
  apply well.noO
  rw [next_active,grid_play leg,s.layout]
  exact earlyKey col.1 pa pj ja jb col (by unfold freshSet at ck; grind) (by omega) limit

theorem response9 (nd : path.Nodup) (nc : 4∉path) (len : path.length=3)
    (j4 : j≠4) (freshj : j∉path) : ∀ b : Sq,
      ((j,b) ∈ (beforeX path j).moves ∧ Force 34 false ((beforeX path j).play true (j,b))) ↔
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
    · have h := (only (n:=17) (k:=b) fr j4 nj (by omega) (by omega) (.inr (.inl line))).mp win
      rw [ite_eq_right (show size (used path) ≠ 7 by omega)] at h
      exact bad h
    exact third s fr.launch.miss4 nj j4 (by omega) line bad (leg b)
      (by omega) (Force.mono (n:=2*17) win)
  rintro rfl
  have high := upperMove (n:=17) fr j4 nj (by omega) (by omega)
  rw [ite_eq_right (show size (used path) ≠ 7 by omega)] at high
  exact ⟨leg 4,high⟩



#print axioms response9
end Center
end
end UT3.Kernel
