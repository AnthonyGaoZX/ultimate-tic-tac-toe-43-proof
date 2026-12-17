import UT3.Kernel.Depart

/-! After O's specified move on ply 24, X cannot force a win in the next nine X turns. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Cross
open Guard Late Prefix Shift Attack Three

variable {a b c d f g h i j k p q r t x y z : Sq} {m n l : Nat} {Z U W S T R V L P D J K : Sites}
    {v : Profile} {e w : Grid} {B : Goal} {u : Board} {z' : Tile} {o : Option Sq} {turn : Bool}


theorem Dual.direct (s : Dual b d f g k p W J) (fd : f=d) :
    let F := erase (entry f g d k p W J) p f
    Defend 8 F (aim F f) (Held b d J) := by
  have flags := s.flags
  have wk : ordinary b d k := s.ordinaryEq ▸ s.wk
  obtain ⟨S,g',safe,sk⟩ := one4 s.op wk
  have h : Layout d b W S := by rw [s.ordinaryEq];exact g'
  let U := plus J p
  let R := plus J k
  have five : size U=5 := (insert_eq (S:=J) (p:=p) (by grind)).trans (by rw [s.four])
  have row : size R=5 := (insert_eq (S:=J) (p:=k) (by grind)).trans (by rw [s.four])
  have sub : ∀ i, U i → W i := fun _ y => y.elim (s.sub _) (fun e => e.symm ▸ s.wp)
  have subR : ∀ i, R i → W i := fun _ y => y.elim (s.sub _) (fun e => e.symm ▸ s.wk)
  have eq : erase (entry f g d k p W J) p f = fans d b W U R := by
    apply grid_eq;unfold entry erase fans U R plus;grind
  dsimp only
  rw [eq,fd]
  intro B reply
  obtain ⟨v,hv,cap⟩ := h.standard sub subR (by omega) (by omega) (n:=8) (by omega) _ reply
  exact ⟨_,hv,fromCap cap (by unfold R plus;grind) safe⟩

theorem Dual.returning (s : Dual b d f g k p W J) (ji : j=f ∨ j=g) :
    let F := erase (entry f g d k p W J) p j
    Defend 8 F (aim F j) (Held b d J) := by
  have flags := s.flags
  have wk : ordinary b d k := s.ordinaryEq ▸ s.wk
  have wp : ordinary b d p := s.ordinaryEq ▸ s.wp
  dsimp only
  rcases ji with jf|jg
  · subst j
    by_cases fd : f=d
    · exact s.direct fd
    have eq : erase (entry f g d k p W J) p f = weave (clique W) f g k p d J J := by
      apply grid_eq;unfold entry erase weave clique;grind
    rw [eq]
    have stop := eight s.op wk wp (Ne.symm s.pk) s.mode
    have flip : left4 (ordinary b d) k p=J := by
      rw [s.fourEq,s.ordinaryEq]
      funext;unfold left4 without;grind
    dsimp only at stop
    rw [flip,←s.ordinaryEq] at stop
    exact stop
  subst j
  have eq : erase (entry f g d k p W J) p g = weave (clique W) g f p k d J J := by
    apply grid_eq;unfold erase entry weave clique;grind
  rw [eq]
  have stop := eight (f:=g) (g:=f) s.op wp wk s.pk (by grind)
  dsimp only at stop
  rw [← s.ordinaryEq,←s.fourEq] at stop
  exact stop

theorem Dual.nine (s : Dual b d f g k p W J) :
    Secure 9 (entry f g d k p W J) (some p) (Held b d (without W k)) := by
  intro B play
  rcases play.at with stop|⟨j,leg,step⟩
  · exact ⟨_,stop,Held.start⟩
  let F := erase (entry f g d k p W J) p j
  have defn : Defend 8 F (aim F j) (Held b d J) := by
    rcases (s.dests j).mp leg with wj|other
    · exact s.depart wj
    exact s.returning other
  obtain ⟨v,hv,h⟩ := defn _ step
  have flags := s.flags
  refine ⟨_,hv,h.promote ⟨s.wp,s.pk⟩ ?_ (by grind) (by grind)⟩
  rw [s.fourEq];unfold left4 without;grind

#print axioms Dual.nine

end Cross
end
end UT3.Kernel
