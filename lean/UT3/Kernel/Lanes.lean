import UT3.Kernel.Stripes

/-! Choosing an exterior eighth visit. On three exits a compatible pair suffices. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Stripe
open Rim Ring

variable {a b c f g h i j k p q r t x y z : Sq} {m n : Nat} {Z U W S T R : Sites} {v d : Profile}
    {e w F : Grid} {P : Goal}

theorem Table.sendB (s : Table e Z U b g d F) (gb : e g b) : final e g F := by
  have count := size_pos (S:=col e b) (p:=g) gb
  have bg : b≠g := fun e => s.notBB (e.symm ▸ gb)
  exact s.spare (.inr (aim_open gb)) gb (by
    have := s.balance
    rw [bit_false bg]
    omega) s.rel.noneB

theorem Table.free (s : Table e Z U b g d F) (zg : Z g) (dry : size (e g)=0) :
    final e g F := by
  have sg := s.rows _ zg
  obtain ⟨i,j,ui,zj,ne,ni,nj⟩ := s.rel.cold
  have zi := s.sub _ ui
  obtain ⟨q,zq,qg,safe⟩ : ∃ q, Z q ∧ q≠g ∧ ∀ y, ¬F q y := by
    by_cases ig : i=g
    · exact ⟨j,zj,by grind,nj⟩
    exact ⟨i,zi,ig,ni⟩
  have high := s.rows q zq
  have sum := s.both qg
  have colN := s.incoming q zq
  obtain ⟨p,hp⟩ := pick (S:=col e q) (by omega)
  exact s.spare (.inl (aim_empty (empty_of_zero dry))) hp (by have := bit_le (q=p);omega) safe

theorem Table.sole (s : Table e Z U b g d F) (zg : Z g) (_closed : ¬e g b)
    (one : size (e g)=1) : final e g F := by
  obtain ⟨j,hj⟩ := pick (S:=e g) (by omega)
  have gb := s.other zg
  have d1 := s.rows g zg
  have db := s.both gb
  have room := s.hub
  apply s.rel.tail
  refine ⟨g,j,.inr (aim_open hj),hj,?_⟩
  intro i h act leg
  have u : Eighth e g j i h := ⟨hj,act,leg⟩
  have ig : i≠g := by
    intro eq
    subst i
    have a := lost hj g
    have b := size_pos leg
    rw [bit_true rfl] at a
    omega

  have cup : CanUseB (after8 e g j i h) b := by
    intro q _
    have loss := u.loss b
    rw [bit_false (Ne.symm gb)] at loss
    have := bit_le (b=i)
    omega
  apply s.shot u cup
  intro zh pos low
  have count := u.loss h
  by_cases hg : h=g
  · subst h
    rw [bit_true rfl] at count
    omega
  have := s.both hg
  have := s.rows _ zh
  have := u.diff ig
  omega

theorem sameAim (e : Grid) (j : Sq) : allows (aim e j) j := by
  unfold allows aim; split <;> simp

theorem Table.narrow (s : Table e Z U b g d F) (zg : Z g) (closed : ¬e g b)
    (twoLeft : size (e g)=2) : final e g F := by
  have na := s.rows g zg
  obtain ⟨j,use,exit⟩ : ∃ j, e g j ∧ (j=g ∨ ¬e j g) := by
    rcases s.witness zg with ⟨j,use,h⟩|bad
    · have jb : j≠b := by grind
      exact ⟨j,use,by grind⟩
    have := size_zero bad
    omega
  have zj := (s.dest g j use).resolve_right (fun a => closed (a ▸ use))
  have alive (q : Sq) (hq : e g q) : bit (q=g) < size (e q) := by
    have zq := (s.dest g q hq).resolve_right (fun a => closed (a ▸ hq))
    by_cases qg : q=g
    · subst q;rw [bit_true rfl];omega
    have := s.both qg
    have := s.rows q zq
    rw [bit_false qg]
    omega

  apply s.select use (alive j use)
  intro h hit zh _ low
  have u : Eighth e g j j h := ⟨use,sameAim _ _,hit⟩
  have hg : h≠g := by
    intro eq
    subst h
    have back := hit.1
    have gone := hit.2
    grind
  have := s.both hg
  have := s.rows _ zh
  have := u.low rfl
  omega

theorem Table.fixed (s : Table e Z U b g d F) (zg : Z g) (sz : size (e g)=3)
    (use : e g j) (other : e g q) (jq : j≠q) (safe : ¬F j q)
    (zj : Z j) (wide : j≠g → 4≤size (e j)) : final e g F := by
  have ng := s.rows _ zg
  have room : bit (j=g) < size (e j) := by
    by_cases jg : j=g
    · subst j;rw [bit_true rfl];omega
    have := wide jg
    have := bit_le (j=g)
    omega
  apply s.select use room
  intro h hit zh _ low
  have u : Eighth e g j j h := ⟨use,sameAim _ _,hit⟩
  have count := u.loss h
  by_cases hg : h=g
  · subst h
    have gj : g≠j := by have := hit.2;grind
    rw [bit_true (rfl : g=g),bit_false gj] at count
    exact ⟨q,⟨⟨other,by grind⟩,by grind⟩,safe,by omega⟩
  by_cases hj : h=j
  · subst h
    have := wide hg
    have := u.low rfl
    omega
  rw [bit_false hj,bit_false hg] at count
  have := s.both hg
  have := s.rows _ zh
  omega

theorem Table.middle (s : Table e Z U b g d F) (zg : Z g) (closed : ¬e g b)
    (sz : size (e g)=3) : final e g F := by
  have sub (q) (m : e g q) := (s.dest _ _ m).resolve_right (fun eq => closed (eq ▸ m))
  obtain ⟨j,q,ej,eq,jq,safe⟩ := s.rel.pair sub (by omega)
  by_cases ok : j≠g → 4≤size (e j)
  · exact s.fixed zg sz ej eq jq safe (sub _ ej) ok
  apply s.fixed zg sz eq ej jq.symm (fun h => safe ((s.rel.sym _ _).mpr h)) (sub _ eq)
  intro qg
  have jg : j≠g := fun t => ok fun ne => (ne t).elim
  have wj : size (e j) < 4 := Nat.lt_of_not_ge (fun w => ok (fun _ => w))
  have := s.triple jq jg qg
  have := s.rows g zg
  have := s.rows j (sub _ ej)
  have := s.rows q (sub _ eq)
  omega

def tight (e : Grid) (Z : Sites) (i : Sq) :=
  ∃ h, Z h ∧ (h=i ∧ size (e h)=0 ∨ e i h ∧ size (e h)≤2 ∨ h=i ∧ size (e h)=3)

theorem Table.tightCount (s : Table e Z U b g d F) : size (tight e Z) ≤ 3 := by
  by_cases high : ∃ h, Z h ∧ size (e h)≤2
  · obtain ⟨h,zh,short⟩ := high
    have col := s.column _ zh
    let bad := fun i => e i h ∨ (i=h ∧ size (e h)=0)
    have sub : size (tight e Z) ≤ size bad := by
      apply size_mono
      rintro i ⟨p,zp,w⟩
      have ph : p=h := by
        apply Classical.byContradiction
        intro ne
        have := s.both ne
        have := s.rows _ zp
        have := s.rows _ zh
        rcases w with ⟨_,x⟩|⟨_,x⟩|⟨_,x⟩ <;> omega
      subst p
      unfold bad
      grind
    by_cases zero : size (e h)=0
    · have count : size (fun i => i=h) = 1 := bit_unit h
      have coarse : size bad ≤ size (Ring.col e h) + size (fun i => i=h) := by
        apply Nat.le_trans _ (union_bound _ _)
        apply size_mono
        unfold bad Ring.col
        grind
      omega
    have fallback : size bad ≤ size (Ring.col e h) := size_mono fun i v =>
      v.resolve_right fun u => zero u.2
    omega
  have simple (i) (bad : tight e Z i) : 3≤d i := by
    obtain ⟨h,zh,w⟩ := bad
    have sz : 2<size (e h) := Nat.lt_of_not_ge fun t => high ⟨h,zh,t⟩
    have hi : h=i := by grind
    have := s.rows h zh
    subst h
    grind
  have few : size (tight e Z)≤2 := by
    by_cases pos : 0<size (tight e Z)
    · obtain ⟨p,hp⟩ := pick pos
      have bound : size (without (tight e Z) p) ≤ 1 := by
        apply small_iff.mpr
        rintro i j ⟨hi,ip⟩ ⟨hj,jp⟩
        apply Classical.byContradiction
        intro ne
        have := s.triple ne ip jp
        have := simple p hp
        have := simple i hi
        have := simple j hj
        omega
      have := Attack.drop hp
      omega
    omega
  omega

theorem Table.wide (s : Table e Z U b g d F) (closed : ¬e g b) (sz : 4≤size (e g)) :
    final e g F := by
  obtain ⟨i,use,ok⟩ := choose_outside (S:=e g) (T:=tight e Z)
    (by have := s.tightCount;omega)
  have zi := (s.dest _ _ use).resolve_right (fun eq => closed (eq ▸ use))
  have live : bit (i=g)<size (e i) := by
    by_cases eq : i=g
    · subst i;rw [bit_true rfl];omega
    rw [bit_false eq]
    exact Nat.pos_of_ne_zero fun dry => ok ⟨i,zi,.inl ⟨rfl,dry⟩⟩
  apply s.select use live
  intro h hit zh _ low
  have u : Eighth e g i i h := ⟨use,sameAim _ _,hit⟩
  have total := u.loss h
  have ne : h≠g := by
    intro eq
    have := u.low rfl
    subst h
    omega
  rw [bit_false ne] at total
  apply False.elim
  apply ok
  refine ⟨h,zh,?_⟩
  by_cases small : size (e h)≤2
  · exact .inr (.inl ⟨hit.1,small⟩)
  have hi : h=i := Classical.byContradiction fun diff => by rw [bit_false diff] at total;omega
  have := bit_le (h=i)
  exact .inr (.inr ⟨hi,by omega⟩)

theorem Table.exterior (s : Table e Z U b g d F) (zg : Z g) : final e g F := by
  by_cases b1 : e g b
  · exact s.sendB b1
  by_cases dry : size (e g)=0
  · exact s.free zg dry
  by_cases one : size (e g)=1
  · exact s.sole zg b1 one
  by_cases two : size (e g)=2
  · exact s.narrow zg b1 two
  by_cases three : size (e g)=3
  · exact s.middle zg b1 three
  exact s.wide b1 (by omega)

end Stripe
end
end UT3.Kernel
