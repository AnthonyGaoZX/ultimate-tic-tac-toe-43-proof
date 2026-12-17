import UT3.Kernel.SafeFour

/-! Legal exits at b. The two repeatable transitions, before and after b4. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Three
open Guard Late

variable {a b c d f g h i j k p q r t x y z : Sq} {m n l : Nat} {Z U W S T R V L : Sites}
    {v : Profile} {e w : Grid} {B : Goal} {u : Board} {z' : Tile} {o : Option Sq} {turn : Bool}


open Prefix Shift Attack

def Response (w : Board) (n : Nat) (r : Move) :=
  ExactLeft (n+1) true w ∧ (∀ m, Best w n m ↔ m=r) ∧ ExactLeft n false (w.play true r)

def OpenB (u : Board) (b : Sq) (U : Sites) := Reserve u b U ∧ Stamp u b

def AwaitD (u : Board) (b d : Sq) (U : Sites) :=
  Once u b d d U ∧ Force (2*(6+size U)) false u

theorem OpenB.moves (s : OpenB u b U) (i j : Sq) :
    (i,j)∈u.moves ↔ i=b ∧ (j=4 ∨ U j) := by
  have open4 := s.1.free.1
  have slot := ((move_iff _ _ _).mp open4).2
  have sub := s.1.sub
  rw [move_iff,s.1.act,aim_open slot,allows_some,s.1.slots]
  unfold circle wheel edge others
  grind

theorem AwaitD.moves (s : AwaitD u b d U) (i j : Sq) :
    (i,j)∈u.moves ↔ i=b ∧ (j=d ∨ U j) := by
  have slot := ((move_iff _ _ _).mp s.1.second.1).2
  have bd := s.1.op.1.2.2
  have nb : ¬ordinary b d b := by simp [ordinary,outer,others]
  rw [move_iff,s.1.act,aim_open slot,allows_some,s.1.slots]
  unfold beforeSecond edge fans;grind

theorem OpenB.next (s : OpenB u b U) (uk : U k) :
    Response (u.play false (b,k)) (2*(5+size U)) (k,b) ∧
    OpenB (pairPlay u b k k b) b (without U k) := by
  have w := s.1.accurate uk
  have r := s.1.reply uk
  have best := (r _).mpr rfl
  have kf := s.1.sub _ uk
  exact ⟨⟨w,r,exactStep w best⟩,s.1.again uk,
    (s.2.send (s.1.out uk).1 (Ne.symm s.1.ne)).back best.1 kf.1 kf.2⟩

theorem AwaitD.next (s : AwaitD u b d U) (uk : U k) :
    Response (u.play false (b,k)) (2*(5+size U)) (k,b) ∧
    AwaitD (pairPlay u b k k b) b d (without U k) := by
  obtain ⟨o,correct,t,w⟩ := nextD s.1 s.2 uk
  have after := holdD t w
  have drop : size (without U k)+1=size U := drop_eq uk
  rw [show 2*(6+size (without U k))=2*(5+size U) by omega] at after
  obtain ⟨win,safe⟩ := afterO s.1 s.2 o
  exact ⟨⟨prior win safe (fun m => (correct m).mp) after,correct,after⟩,t,w⟩

theorem AwaitD.last (s : AwaitD u b d U)
    (low : ExactLeft (2*(5+size U)) false (pairPlay u b d d d)) :
    Response (u.play false (b,d)) (2*(5+size U)) (d,d) := by
  obtain ⟨win,safe⟩ := afterO s.1 s.2 s.1.second.1
  exact ⟨prior win safe s.1.chooseD low,Late.single win safe s.1.chooseD,low⟩

theorem OpenB.free (s : OpenB u b U) {m : Move}
    (only : ∀ j, Best (u.play false (b,4)) (2*(5+size U)) j ↔ j=m)
    (low : ExactLeft (2*(5+size U)) false ((u.play false (b,4)).play true m)) :
    Response (u.play false (b,4)) (2*(5+size U)) m := by
  obtain ⟨_,_,_,safe,win⟩ := s.1.free
  exact ⟨prior win safe (fun j => (only j).mp) low,only,low⟩

theorem OpenB.first (s : OpenB u b U) (op : Opposite b d) (ud : U d)
    (only : ∀ j, Best (u.play false (b,4)) (2*(5+size U)) j ↔ j=(d,b)) :
    Response (u.play false (b,4)) (2*(5+size U)) (d,b) ∧
    AwaitD (pairPlay u b 4 d b) b d (without U d) := by
  have t := (s.1.special op ud (.inl rfl) (.inr rfl) (Ne.symm op.1.2.1)).2.2
  have win := ((only _).mpr rfl).2
  have drop : size (without U d)+1=size U := drop_eq ud
  have w : Force (2*(6+size (without U d))) false (pairPlay u b 4 d b) := win.weaken (by omega)
  have val := holdD t w
  rw [show 2*(6+size (without U d))=2*(5+size U) by omega] at val
  exact ⟨s.free only val,t,w⟩

end Three
end
end UT3.Kernel
