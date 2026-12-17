import UT3.Kernel.Arrival

/-! An ordinary departure from p. Only b,d,j may be won after X pj. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Cross
open Guard Late Prefix Shift Attack Three

variable {a b c d f g h i j k p q r t x y z : Sq} {m n l : Nat} {Z U W S T R V L P D J K : Sites}
    {v : Profile} {e w : Grid} {B : Goal} {u : Board} {z' : Tile} {o : Option Sq} {turn : Bool}


theorem Dual.shortcut (s : Dual b d f g k p W J) (fb : f=b) :
    let F := erase (entry f g d k p W J) p k
    Defend 8 F (aim F k) (Ceiling (trio b d k) J) := by
  let F := erase (entry f g d k p W J) p k
  have flags := s.flags
  have den : Dense F d b W k 0 :=
    (Links.full W).close (s.bounds.flip.sub (fun _ _ y => y.1))
      (fun _ _ y z => ⟨.inl z,by grind⟩)
  have move : F k d := by unfold F erase entry;grind
  have room (i : Sq) (ji : J i) : F b i := by unfold F erase entry;grind
  have same : F d=entry f g d k p W J d := by funext;unfold F erase;grind
  have mirror (i : Sq) : F d i ↔ erase F k d i d := by unfold F erase entry;grind
  dsimp only
  intro B play
  obtain ⟨v,hv,cap⟩ := den.into s.sub (by grind) (Nat.le_of_eq s.four)
    (by unfold F erase entry;grind) mirror room (n:=8) (by rw [same,s.length,s.four];decide)
    move (by grind) _ play
  exact ⟨v,hv,Ceiling.cap cap (.inr (.inl rfl)) (fun _ y => y)⟩

theorem Dual.reject (s : Dual b d f g k p W J) (wj : W j) :
    let F := erase (entry f g d k p W J) p j
    Defend 8 F (aim F j) (Ceiling (trio b d j) J) := by
  let e := entry f g d k p W J
  have flags := s.flags
  dsimp only
  by_cases good : f=d ∨ j≠k
  · by_cases jp : j=p
    · subst j
      have eq : erase e p p=bend e p p (fun _ => False) := by
        apply grid_eq;unfold bend clip both erase;grind
      change Defend 8 (erase e p p) (aim (erase e p p) p) _
      rw [eq]
      intro B reply
      obtain ⟨v,hv,cap⟩ := s.afterJ (j:=p) wj good (D:=fun _ => False)
        (by simp) (n:=8) (by simp [size_none]) _ reply
      exact ⟨_,hv,cap.widen (by unfold pair trio;grind) (fun _ x => x)⟩
    intro B reply
    let F := erase (erase e p j) j j
    have jj : erase e p j j j := ⟨.inl ⟨wj,wj⟩,by grind⟩
    have out : F j p := ⟨⟨.inl ⟨wj,s.wp⟩,by grind⟩,by grind⟩
    have next := reply.next jj ⟨p,out⟩
    have used : ¬F j j := by unfold F erase;grind
    have sym (i : Sq) (ip : i≠p) (v : F j i) : F i j := by
      unfold F e erase entry at v ⊢
      grind
    rcases sweep used out sym next with ⟨v,hv,a⟩|⟨D,_,paid,send⟩
    · exact ⟨v,hv,Ceiling.single a (.inr (.inr rfl))⟩
    have eq : erase (clip F j D) j p = bend e j p D := by
      apply grid_eq;unfold F bend both clip erase;grind
    rw [eq] at send
    obtain ⟨v,hv,cap⟩ := s.afterJ wj good (D:=D) (fun eq => (jp eq).elim)
      (n:=8-(size D+1)) (by omega) _ send
    have enlarge : Ceiling (trio b d j) J v :=
      cap.widen (by unfold pair trio;grind) (fun _ x => x)
    exact ⟨_,hv,enlarge.jumps (.inr (.inr rfl))⟩
  have jk : j=k := by grind
  subst j
  exact s.shortcut (by grind)

theorem Dual.depart (s : Dual b d f g k p W J) (wj : W j) :
    let F := erase (entry f g d k p W J) p j
    Defend 8 F (aim F j) (Held b d J) := by
  dsimp only
  intro B play
  obtain ⟨v,hv,cap⟩ := s.reject wj _ play
  have no := axisGap s.op (j:=j) (by rw [←s.ordinaryEq];exact wj)
  exact ⟨_,hv,cap.safe (fun _ y => .inl y) (no.sub (by unfold plus trio;grind))⟩

#print axioms Dual.depart

end Cross
end
end UT3.Kernel
