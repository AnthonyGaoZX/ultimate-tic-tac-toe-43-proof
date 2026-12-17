import UT3.Kernel.SpentFour

/-! Free choice on ply 25. To refute 41, reserve O's last move for the parity reduction. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Three
open Guard Late

variable {a b c d f g h i j k p q r t x y z : Sq} {m n l : Nat} {Z U W S T R V L : Sites}
    {v : Profile} {e w : Grid} {B : Goal} {u : Board} {z' : Tile} {o : Option Sq} {turn : Bool}


open Prefix Shift Attack

theorem o_preserves_x (leg : (i,j)∈u.moves) :
    (u.play false (i,j)).won true=u.won true := by
  unfold Board.won
  congr 1
  funext k
  by_cases ki : k=i
  · subst k
    have mark : (u.play false (i,j)).atF i=put (u.atF i) false j := by
      simp [Board.play,Board.atF]
    rw [mark,(put_spec _ false _ (legal_parts leg).2).2]
    simp [updatedOwner,color]
    split <;> grind
  rw [untouched _ _ ki]

theorem lastO (win : Force (2*n+1) false u) : Force (2*n) false u := by
  induction n generalizing u with
  | zero =>
    rw [Force] at win
    rcases win with done|⟨_,room,step⟩
    · exact done
    obtain ⟨⟨i,j⟩,leg⟩ := List.exists_mem_of_ne_nil _ room
    change u.won true=true
    rw [← o_preserves_x leg]
    exact step _ leg
  | succ n ih =>
    rw [Nat.mul_succ,Nat.add_assoc,Force] at win
    rw [Nat.mul_succ,Force]
    rcases win with done|⟨safe,room,step⟩
    · exact .inl done
    refine .inr ⟨safe,room,?_⟩
    intro m leg
    have w := step m leg
    rw [Force] at w ⊢
    rcases w with done|⟨s,r,y⟩
    · exact .inl done
    obtain ⟨a,ok,go⟩ := y
    exact .inr ⟨s,r,a,ok,ih go⟩

theorem OpenB.fast (t : OpenB u b U) (op : Opposite b d) (num : size U=4)
    {m : Move} (best : Best (u.play false (b,4)) (2*(4+size U)) m) :
    ¬U d ∧ m=(d,d) := by
  rcases m with ⟨h,j⟩
  have g := freed t.1 t.2
  obtain ⟨oh,opts⟩ := t.1.optionsAt (by decide : 1≤4) (by decide) (by omega) best
  rcases opts with jh|⟨jb,uh⟩
  · subst j
    by_cases uh : U h
    · exact (g.freshFour op num uh best.1 best.2).elim
    by_cases hd : h=d
    · subst h;exact ⟨uh,rfl⟩
    obtain ⟨c,lo⟩ := g.takeSpent oh (plainDiff _ _ _ ((opposites _ _).mp op).2 hd) uh best.1
    exact (c.fourSpent lo op hd num best.2).elim
  subst j
  by_cases hd : h=d
  · subst h
    have s := (t.1.special op uh (.inl rfl) (.inr rfl) (Ne.symm op.1.2.1)).2.2
    have drop : size (without U d)+1=size U := drop_eq uh
    have val := holdD s (best.2.weaken (by omega))
    exact (val.2 _ (by omega) best.2).elim
  have no := noLine.three (plainDiff _ _ _ ((opposites b d).mp op).2 hd)
  exact (g.forbidB uh (by omega) no best.1 (best.2.weaken (by omega))).elim

theorem OpenB.release24 (t : OpenB u b U) (op : Opposite b d) (num : size U=4)
    (block : ¬U d → ¬Force 16 false (pairPlay u b 4 d d)) :
    ExactLeft 19 true (u.play false (b,4)) := by
  obtain ⟨_,_,_,live,high⟩ := t.1.free
  refine ⟨high.weaken (by omega),?_⟩
  intro n nlt win
  obtain ⟨i,j,ok,slot,fast⟩ := force_take (n:=17) (win.weaken (by omega)) live
  have short := lastO (n:=8) fast
  obtain ⟨nd,eq⟩ := t.fast op num (m:=(i,j)) ⟨(move_iff _ _ _).mpr ⟨ok,slot⟩,
    short.weaken (by omega)⟩
  rw [eq] at short
  exact block nd short

#print axioms OpenB.release24

end Three
end
end UT3.Kernel
