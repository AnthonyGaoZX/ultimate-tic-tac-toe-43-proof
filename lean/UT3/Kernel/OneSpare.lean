import UT3.Kernel.Jump

/-! O keeps X entirely in S until the last turn, when one extra destination from T can be used. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Cross
open Guard Late Prefix Shift Attack Three

variable {a b c d f g h i j k p q r t x y z : Sq} {m n l : Nat} {Z U W S T R V L P D J K : Sites}
    {v : Profile} {e w : Grid} {B : Goal} {u : Board} {z' : Tile} {o : Option Sq} {turn : Bool}


structure SpareRow (e : Grid) (V S T : Sites) (k : Sq) (n : Nat) : Prop where
  sub : ∀ i, S i → T i
  free : Fund e k V S n 1
  last : Fund e k V T n 0
  room : Fund e k T (fun _ => True) (n+1) 0
  rows : ∀ i j, S i → e i j → V j

theorem SpareRow.play (s : SpareRow e V S T k n) (x : e k j) (vj : V j) :
    Defend n (erase e k j) (aim (erase e k j) j) (Ceiling S T) := by
  induction n generalizing e k j with
  | zero => exact fun _ step => ⟨_,step.1 rfl,.zero⟩
  | succ n ih =>
    intro B step
    by_cases ok : ∃ q, erase e k j j q ∧ S q
    · obtain ⟨q,o,sq⟩ := ok
      have next := step.next o (s.room.room x o (s.sub q sq))
      rcases next.at with stop|⟨i,y,reply⟩
      · exact ⟨_,stop,.zero⟩
      have new : SpareRow (erase (erase e k j) j q) V S T q n :=
        ⟨s.sub,s.free.next x o,s.last.next x o,s.room.next x o,
          fun _ _ si a => s.rows _ _ si a.1.1⟩
      obtain ⟨v,hv,c⟩ := ih new y (s.rows q i sq y.1.1) _ reply
      exact ⟨_,hv,c.step sq⟩
    have none : supply (erase e k j) S j=0 := size_zero (fun i y => ok ⟨i,y⟩)
    have live := s.free.live x vj
    have eq : n=0 := by omega
    subst n
    have last := s.last.live x vj
    obtain ⟨q,o,tq⟩ := pick (S:=fun q => erase e k j j q ∧ T q)
      (by unfold supply at last;omega)
    have next := step.next o (s.room.room x o tq)
    rcases next.at with stop|⟨i,_,reply⟩
    · exact ⟨_,stop,.zero⟩
    refine ⟨_,reply.1 rfl,?_⟩
    intro a _
    by_cases eq : a=q
    · subst a;simp [nilV,tq]
    simp [add_other eq,nilV]

theorem cutoff (nt : ¬T k) (free : ∀ i, V i → n ≤ supply e T i)
    (big : ∀ i, T i → n+1 ≤ supply e (fun _ => True) i)
    (sub : ∀ i, without T z i → S i) (rows : ∀ i j, without T z i → e i j → V j)
    (start : ∀ j, e k j → V j) :
    Secure (n+1) e (some k) (Ceiling (plus S k) T) := by
  have r : SpareRow e V (without T z) T k n := by
    refine ⟨fun _ a => a.1,Fund.start ?_ (.inr (fun a => nt a.1)),
      Fund.start (by simpa using free) (.inr nt),Fund.start (by simpa using big) (.inl nt),rows⟩
    exact fun i vi => Nat.le_trans (free _ vi) (supply_cut e i z T)
  intro B play
  rcases play.at with stop|⟨j,x,reply⟩
  · exact ⟨_,stop,.zero⟩
  obtain ⟨v,hv,soft⟩ := r.play x (start _ x) _ reply
  have c : Ceiling (plus S k) T v := fun i ni =>
    soft i (fun t => ni (.inl (sub _ t)))
  exact ⟨_,hv,c.step (.inr rfl)⟩

#print axioms cutoff

end Cross
end
end UT3.Kernel
