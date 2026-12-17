import UT3.Kernel.ShortScreen

/-! Three collinear previous destinations. O wins b,4,h if X always returns to h. One forced return suffices. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Three
open Guard Late

variable {a b c d f g h i j k p q r t x y z : Sq} {m n l : Nat} {Z U W S T R V L : Sites}
    {v : Profile} {e w : Grid} {B : Goal} {u : Board} {z' : Tile} {o : Option Sq} {turn : Bool}


open Prefix Shift Attack

theorem Returned.owned (t : Returned u b h U)
    (line : Far.lineOf (rest2 (ordinary b h) U)) : owner (u.atF b)=2 := by
  apply t.low.good
  obtain ⟨l,hl,ok⟩ := line
  have ink (i : Sq) (hi : touches l i) : digit (u.atF b) i=2 := by
    obtain ⟨wi,nu⟩ := ok i hi
    have nz : digit (u.atF b) i≠0 := by
      intro x
      apply nu
      rw [←t.left.1];exact (grid_iff _ _ _).mpr x
    have ne : digit (u.atF b) i≠1 := by
      intro x
      exact (t.single _ x).elim wi.1.2 wi.2
    have lt : digit (u.atF b) i<3 := Nat.mod_lt _ (by decide)
    omega
  obtain ⟨s,x,y⟩ := (touch_three l).mp ink
  exact List.any_eq_true.mpr ⟨l,hl,by simp [s,x,y]⟩

theorem noOne (low : ∀ i, i≠k → 1≤charge u i) : ¬u.won true=true := by
  intro won
  obtain ⟨l,hl,pay⟩ := won_budget won 0
  apply noLine.pair k k l hl
  intro i hi
  by_cases ik : i=k
  · exact .inl ik
  have a := low _ ik
  have q := (pay _ hi).1
  unfold nilV at q;omega

theorem Returned.quick (t : Returned u b h U) (op : Opposite b h)
    (line : Far.lineOf (rest2 (ordinary b h) U))
    (wk : ordinary b h k) (gone : ¬U k) (wj : ordinary b h j) (jk : j≠k)
    (winH : Far.lineOf (plus (pair k j) b)) : ¬Force (2*(4+size U)) false u := by
  intro win
  have kh := wk.2
  have kb := wk.1.2
  have bh := op.1.2.2
  have fh := op.1.2.1
  have fk := Ne.symm wk.1.1
  have yr : grid u h k := by rw [t.left.2];exact wk
  have o := (move_iff _ _ _).mpr ⟨.inr (t.act.trans (aim_open yr)),yr⟩
  have back : grid (u.play false (h,k)) k h := by
    rw [grid_play o,t.slots]
    exact ⟨.inr (.inr (.inl ⟨rfl,wk⟩)),by grind⟩
  have one (i : Sq) : 1≤charge (u.play false (h,k)) i := by
    simpa using Nat.le_trans (t.one i) (cost_step o false i)
  rw [show 4+size U=(3+size U)+1 by omega] at win
  obtain ⟨a,p,x,high⟩ := night o win (no_x_win t.one) (no_x_win one)
  have active := (next_active u false h k).trans (aim_open back)
  have ak : a=k := by have := ((move_iff _ _ _).mp x).1;unfold allows at this;grind
  subst a
  have lend : Lend u b h U (ordinary b h) :=
    ⟨Ne.symm op.1.1,t.hb,t.sub,fun _ v => v,t.slots,t.act,t.marks,t.one,t.two⟩
  have ph := Carried.off lend wk gone ((opposites b h).mp op).2 (fun c => c.2.1 rfl)
    o x (high.weaken (by omega))
  subst p
  let w := pairPlay u h k k h
  have two (i : Sq) (ik : i≠k) : 1≤charge w i := by
    simpa [ik] using Nat.le_trans (t.one i) (cost_pair o x i)
  have slot : grid w h j := by
    have openJ : grid u h j := by rw [t.left.2];exact wj
    rw [show w=pairPlay u h k k h from rfl,pairPlay,grid_play x,grid_play o]
    exact ⟨⟨openJ,by grind⟩,by grind⟩
  have last : (h,j)∈w.moves :=
    (move_iff _ _ _).mpr ⟨.inr ((next_active _ _ _ _).trans (aim_open slot)),slot⟩
  let lastBoard := w.play false (h,j)
  have safe : ¬lastBoard.won true = true := by
    apply noOne (k:=k)
    intro i ik
    simpa using Nat.le_trans (two _ ik) (cost_step last false i)
  have band := t.band (S:=pair k j) (by unfold pair;grind) winH
  have top : owner (lastBoard.atF h)=2 := by
    have s := band.step (t.one _) o (turn:=false) (by simp)
    have r : Band w h (pair k j) := s.step (one _) x (turn:=true) (by grind)
    apply (r.step (two h (Ne.symm kh)) last (turn:=false) (by simp)).earned
    intro i yi
    rw [grid_play last,show w=pairPlay u h k k h from rfl,pairPlay,grid_play x,grid_play o] at yi
    unfold erase at yi
    unfold pair;grind
  have low : owner (lastBoard.atF b)=2 := by
    rw [show lastBoard=w.play false (h,j) from rfl,untouched _ _ bh,show w=pairPlay u h k k h from rfl,pairPlay,
      untouched _ _ (Ne.symm kb),untouched _ _ bh]
    exact t.owned line
  have mid : owner (lastBoard.atF 4)=2 := by
    rw [show lastBoard=w.play false (h,j) from rfl,untouched _ _ fh,show w=pairPlay u h k k h from rfl,pairPlay,
      untouched _ _ fk,untouched _ _ fh]
    exact t.mid
  have won : lastBoard.won false=true := by
    obtain ⟨l,hl,ok⟩ := op.2.1
    have all (i : Sq) (hi : touches l i) : owner (lastBoard.atF i)=2 := by
      have := ok _ hi;unfold trio at this;grind
    obtain ⟨a,c,e⟩ := (touch_three _).mp all
    exact List.any_eq_true.mpr ⟨l,hl,by simp [a,c,e,color]⟩
  have fin : Force (2*(2+size U)+1) true lastBoard := by
    exact pass (high.weaken (by omega)) (noOne two) last
  rw [Force] at fin
  have := (fin.resolve_left safe).1
  grind

#print axioms Returned.quick

end Three
end
end UT3.Kernel
