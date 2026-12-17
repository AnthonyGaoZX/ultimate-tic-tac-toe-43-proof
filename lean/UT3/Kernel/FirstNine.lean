import UT3.Kernel.Third

/-! The first nine X moves and every intervening value, for every physical history of central returns. The newest exit is the head of the list. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Prefix
open Attack

variable {a b c d f i j k p q r : Sq} {m n : Nat} {T I W P M U S D : Sites} {v : Profile}
    {e w : Grid} {g : Option Sq} {B : Goal} {u : Board} {path : List Sq}


theorem allResponses (nd : path.Nodup) (nc : 4∉path) (le : path.length ≤ 7)
    (j4 : j≠4) (fresh : j∉path) (k : Sq) :
    ((j,k) ∈ (beforeX path j).moves ∧
      Force (40-2*path.length) false ((beforeX path j).play true (j,k))) ↔
    k=answerAt path j := by
  by_cases six : 6≤path.length
  · exact response nd nc le j4 fresh (.inr (.inr six)) k
  rw [answerAt,ite_eq_right (show path.length≠7 by omega)]
  by_cases two : path.length ≤ 2
  · exact Rim.response7 path nd nc two j4 fresh k
  by_cases three : path.length=3
  · rw [three];exact Center.response9 nd nc three j4 fresh k
  by_cases four : path.length=4
  · rw [four];exact Center.response11 nd nc four j4 fresh k
  have five : path.length=5 := by omega
  rw [five];exact Center.response13 nd nc five j4 fresh k

theorem routes (nd : path.Nodup) (nc : 4∉path)
    (j4 : j≠4) (fresh : j∉path) :
    (∀ p ∈ (centre path).moves, p.1=4 ∧ p.2≠4 ∧ p.2∉path) ∧
    (4,j) ∈ (centre path).moves ∧ (∀ p ∈ (beforeX path j).moves, p.1=j) := by
  obtain ⟨fr,_⟩ := path_standard nd nc
  obtain ⟨law,s,_⟩ := playO fr j4 (show ¬used path j from fresh)
  refine ⟨?_,law,?_⟩
  · rintro ⟨i,k⟩ h
    have open1 : grid (centre path) 4 j := ((move_iff _ _ _).mp law).2
    obtain ⟨act,vac⟩ := (move_iff _ _ _).mp h
    rw [fr.frame.active,aim_open open1,allows_some] at act
    subst i
    rw [fr.frame.layout] at vac
    change 4=4 ∧ k≠4 ∧ ¬used path k
    unfold blankNet at vac
    grind
  rintro ⟨i,k⟩ h
  have act := ((move_iff _ _ _).mp h).1
  unfold beforeX at act
  rw [s.active,allows_some] at act
  exact act.symm

theorem noEarly (nd : path.Nodup) (nc : 4∉path)
    (j4 : j≠4) (fresh : j∉path) (remain : path.length+n=7) :
    ¬Force (40-2*path.length) true (beforeX path j) := by
  induction n generalizing path j with
  | zero =>
    obtain ⟨fr,num⟩ := path_standard nd nc
    have eq := Nat.add_zero path.length
    rw [show path.length = 7 by omega]
    exact no26 fr j4 fresh (by omega)
  | succ n ih =>
    intro early
    obtain ⟨fr,num⟩ := path_standard nd nc
    obtain ⟨law,s,_,leg⟩ := playO fr j4 (show ¬used path j from fresh)
    have safe := no_x_win (u:=beforeX path j) fun i =>
      Nat.le_trans (by decide : 1≤2) (s.gap i).1
    rw [show 40-2*path.length= (38-2*path.length)+1+1 by omega] at early
    obtain ⟨i,k,hg,vac,next⟩ := force_take early safe
    have m := (move_iff _ _ _).mpr ⟨hg,vac⟩
    have hj := (routes nd nc j4 fresh).2.2 _ m
    change i=j at hj
    subst i
    have ans := (allResponses nd nc (by omega) j4 fresh k).mp
      ⟨m,next.weaken (by omega)⟩
    rw [answerAt,ite_eq_right (show path.length≠7 by omega)] at ans
    subst k
    let more := j::path
    have newnd : more.Nodup := List.nodup_cons.mpr ⟨fresh,nd⟩
    have newnc : 4∉more := by simp [more,nc,Ne.symm j4]
    obtain ⟨nextFr,count⟩ := path_standard newnd newnc
    have len : more.length=path.length+1 := rfl
    obtain ⟨q,hq,out⟩ := pick (S:=fun q => ¬used more q ∧ q≠4)
      (by
        have co := complement (used more)
        have de := drop_le (fun q => ¬used more q) 4
        omega)
    have now := (playO nextFr out hq).1
    have clean := no_x_win (u:=centre more) fun i =>
      Nat.le_trans (by decide : 1≤2) (nextFr.frame.gap i).1
    obtain ⟨allow,cell⟩ := (move_iff _ _ _).mp now
    have ahead := force_send next clean allow cell
    exact ih newnd newnc out hq (by omega) (ahead.weaken (by omega))

def ExactLeft (n : Nat) (x : Bool) (u : Board) :=
  Force n x u ∧ ∀ m<n, ¬Force m x u

theorem times (nd : path.Nodup) (nc : 4∉path) (le : path.length≤7)
    (j4 : j≠4) (fresh : j∉path) :
    ExactLeft (42-2*path.length) false (centre path) ∧
    ExactLeft (41-2*path.length) true (beforeX path j) ∧
    ExactLeft (40-2*path.length) false ((beforeX path j).play true (j,answerAt path j)) := by
  obtain ⟨fr,num⟩ := path_standard nd nc
  have startTime : Force (42-2*path.length) false (centre path) := by
    rw [plain_equiv,show 42-2*path.length=2*(21-path.length) by omega]
    have act : Active (view (centre path)) 4 := by
      unfold Active
      rw [view_slots]
      exact fr.frame.active
    exact launch fr.launch act (by omega) (by omega)
  have high : Force (41-2*path.length) true (beforeX path j) := by
    rw [show 41-2*path.length=2*(20-path.length)+1 by omega]
    exact upperBefore fr j4 fresh (by omega) (by omega)
  have lower := noEarly (n:=7-path.length) nd nc j4 fresh (by omega)
  have answer := (allResponses nd nc le j4 fresh (answerAt path j)).mpr rfl
  refine ⟨⟨startTime,?_⟩,⟨high,fun m h win => lower (win.weaken (by omega))⟩,answer.2,?_⟩
  · intro m h early
    have safe := no_x_win (u:=centre path) fun i =>
      Nat.le_trans (by decide : 1≤2) (fr.frame.gap i).1
    obtain ⟨leg,vac⟩ := (move_iff _ _ _).mp (routes nd nc j4 fresh).2.1
    exact lower (force_send (early.weaken (by omega)) safe leg vac)
  intro m h early
  rw [show 41-2*path.length=(40-2*path.length)+1 by omega,Force] at high
  apply lower
  apply Force.weaken (m:=m+1) _ (by omega)
  rw [Force]
  rcases high with stop|⟨safe,left,_⟩
  · exact .inl stop
  refine .inr ⟨safe,left,?_⟩
  simp only [↓reduceIte]
  exact ⟨_,answer.1,early⟩

end Prefix

open Prefix

/-- X must start with the central double and then use these eight replies.
This quantifies over sequences of exits in the original game. -/
theorem first_nine :
    (∀ m : Move, (m∈empty.moves ∧ Force 42 false (empty.play true m)) ↔ m=(4,4)) ∧
    ∀ path : List Sq, path.Nodup → 4∉path → path.length≤7 →
      ∀ j : Sq, j≠4 → j∉path →
        (∀ p ∈ (centre path).moves, p.1=4 ∧ p.2≠4 ∧ p.2∉path) ∧
        (4,j) ∈ (centre path).moves ∧
        (∀ p ∈ (beforeX path j).moves, p.1=j) ∧
        ∀ k : Sq, ((j,k) ∈ (beforeX path j).moves ∧
          Force (40-2*path.length) false ((beforeX path j).play true (j,k))) ↔
          k=if path.length=7 then j else 4 := by
  constructor
  · intro m
    have leg : m∈empty.moves := Far.opening_legal _ _
    rw [plain_equiv,view_play leg,view_start,unique_first]
    simp [leg]
  intro path nd nc le j j4 fresh
  obtain ⟨o,law,x⟩ := routes nd nc j4 fresh
  exact ⟨o,law,x,allResponses nd nc le j4 fresh⟩

theorem exact_prefixes :
    ∀ path : List Sq, path.Nodup → 4∉path → path.length≤7 →
      ∀ j : Sq, j≠4 → j∉path →
        ExactLeft (42-2*path.length) false (centre path) ∧
        ExactLeft (41-2*path.length) true (beforeX path j) ∧
        ExactLeft (40-2*path.length) false ((beforeX path j).play true (j,answerAt path j)) :=
  fun _ nd nc le _ j4 fresh => times nd nc le j4 fresh

#print axioms first_nine
#print axioms exact_prefixes

end
end UT3.Kernel
