import UT3.Kernel.Lanes

/-! When O must leave b, even two remaining dangers must lie on the other side. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Stripe
open Rim Ring

variable {a b c f g h i j k p q r t x y z : Sq} {m n : Nat} {Z U W S T R : Sites} {v d : Profile}
    {e w F : Grid} {P : Goal}


theorem Table.anyU (s : Table e Z U b b d F)
    (h : 0<d b) (use : e b j) (except : 2 ≤ size (e b) → 4 ≤ size (e j)) :
    final e b F := by
  have uj := s.group _ use
  have zj := s.sub _ uj
  have jb := s.other zj
  have start := s.rows _ zj
  rw [bit_true uj] at start
  have lim := s.both jb
  apply s.select use (by rw [bit_false jb];omega)
  intro p hit zp pos low
  have u : Eighth e b j j p := ⟨use,sameAim _ _,hit⟩
  have pb := s.other zp
  have loss := u.loss p
  rw [bit_false pb] at loss
  have safe (q) (target : U q ∨ q=b) : ¬F j q :=
    target.elim (s.rel.within j q uj) (fun eq => eq.symm ▸ s.rel.notB j)
  by_cases up : U p
  · have row := s.rows _ zp
    rw [bit_true up] at row
    by_cases pj : p=j
    · subst p
      rw [bit_true rfl] at loss
      have := s.hub
      have := size_pos use
      have gate := s.sealed j uj rfl (by omega) use hit.1
      obtain ⟨q,m⟩ := pick pos
      exact ⟨q,m,safe q (gate _ m.1.1),by omega⟩
    have := s.both pb
    rw [bit_false pj] at loss
    rcases s.diagonal _ up with openB|loop
    · exact ⟨b,⟨⟨openB,by grind⟩,by grind⟩,s.rel.notB _,fun _ => pb.symm⟩
    exact ⟨p,⟨⟨loop,by grind⟩,by grind⟩,s.rel.within _ _ uj up,by omega⟩
  obtain ⟨q,uq,leg⟩ := s.road h p zp up
  exact ⟨q,⟨⟨leg,by grind⟩,by grind⟩,s.rel.within _ _ uj uq,by grind⟩

theorem Table.viaB (s : Table e Z U b b d F) : final e b F := by
  have cost := s.hub
  obtain ⟨p,q,up,_,_,cold,_⟩ := s.rel.cold
  have zp := s.sub _ up
  have pb := s.other zp
  have d1 := s.rows _ zp
  rw [bit_true up] at d1
  have := s.both pb
  by_cases dry : size (e b)=0
  · have := s.incoming _ zp
    obtain ⟨r,leg⟩ := pick (S:=col e p) (by omega)
    exact s.spare (.inl (aim_empty (empty_of_zero dry))) leg
      (by have := bit_le (p=r);omega) cold
  by_cases all : d b=0
  · have hit : e b p := by
      apply Classical.byContradiction
      intro miss
      have bd : size (e b) ≤ size (without U p) := size_mono fun r h =>
        ⟨s.group _ h,by grind⟩
      have := Attack.drop up
      have := s.three
      omega
    exact s.spare (.inr (aim_open hit)) hit (by rw [bit_false pb];omega) cold
  obtain ⟨i,leg⟩ := pick (S:=e b) (by omega)
  by_cases easy : 2 ≤ size (e b) → 4 ≤ size (e i)
  · exact s.anyU (by omega) leg easy
  have many : 2≤size (e b) := by grind
  obtain ⟨j,ej,ji⟩ := pick (S:=without (e b) i)
    (by have := Attack.drop leg;omega)
  apply s.anyU (by omega) ej
  intro _
  have ui := s.group _ leg
  have uj := s.group _ ej
  have zi := s.sub _ ui
  have zj := s.sub _ uj
  have it := s.rows _ zi
  have jt := s.rows _ zj
  rw [bit_true ui] at it
  rw [bit_true uj] at jt
  have := s.both ji
  omega

theorem Table.close (s : Table e Z U b g d F) : final e g F := by
  rcases s.atG with zg|gb
  · exact s.exterior zg
  subst g
  exact s.viaB

#print axioms Table.close

end Stripe
end
end UT3.Kernel
