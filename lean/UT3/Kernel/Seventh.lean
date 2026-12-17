import UT3.Kernel.LastShot

/-! If O is in an exterior row, choose a safe eighth visit even when that row is nearly out of exits. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Ring
open Rim

variable {a b c f g h i j k p q r t x y z : Sq} {m n : Nat} {Z U W S T R : Sites} {v d : Profile}
    {e w F : Grid} {P : Goal}


theorem Seven.notBB (s : Seven e Z U b g d F) : ¬e b b :=
  fun t => s.nb (s.sub _ (s.group _ t))

theorem Seven.sendB (s : Seven e Z U b g d F) (gb : e g b) : final e g F := by
  have count := size_pos (S:=col e b) (p:=g) gb
  have bg : b≠g := fun e => s.notBB (e.symm ▸ gb)
  exact s.spare (.inr (aim_open gb)) gb (by
    have := s.balance
    rw [bit_false bg]
    omega) s.noneB

theorem Seven.free (s : Seven e Z U b g d F) (zg : Z g) (dry : size (e g)=0) :
    final e g F := by
  have sg := s.rows _ zg
  obtain ⟨i,j,zi,zj,ne,ni,nj⟩ := s.cold
  obtain ⟨q,zq,qg,safe⟩ : ∃ q, Z q ∧ q≠g ∧ ∀ y, ¬F q y := by
    by_cases ig : i=g
    · exact ⟨j,zj,by grind,nj⟩
    exact ⟨i,zi,ig,ni⟩
  have high := s.rows q zq
  have sum := s.both qg
  have colN := s.incoming q zq
  obtain ⟨p,hp⟩ := pick (S:=col e q) (by omega)
  exact s.spare (.inl (aim_empty (empty_of_zero dry))) hp (by have := bit_le (q=p);omega) safe

theorem Seven.sole (s : Seven e Z U b g d F) (zg : Z g) (closed : ¬e g b)
    (one : size (e g)=1) : final e g F := by
  obtain ⟨j,hj⟩ := pick (S:=e g) (by omega)
  have gb := s.other zg
  have d1 := s.rows g zg
  have db := s.both gb
  have room := s.hub
  apply Plan.tail s.toMatching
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
  have cb : ClearHub e b g j d := ⟨fun t => (closed t).elim,by grind⟩
  have cup : CanUseB (after8 e g j i h) b := by
    intro q _
    have loss := u.loss b
    rw [bit_false (Ne.symm gb)] at loss
    have := bit_le (b=i)
    omega
  apply s.shot u cb cup (u.diff ig)
  intro last q use
  have count := u.loss h
  by_cases hg : h=g
  · rw [bit_true hg,hg] at count
    rw [hg] at last
    omega
  rcases s.dest _ _ leg.1 with zh|eq
  · have := s.both hg
    have := s.rows _ zh
    have := u.diff ig
    omega
  subst h
  have ib : b≠i := fun z => s.notBB (z.symm ▸ leg.1)
  rw [bit_false ib,bit_false hg] at count
  omega

def obscure (e : Grid) (Z : Sites) (p : Sq) :=
  ∃ h, Z h ∧ size (e h)≤2 ∧ (h=p ∨ e p h ∧ size (e h)=1)

theorem Seven.rare (s : Seven e Z U b g d F) :
    size (obscure e Z) ≤ 3 := by
  by_cases pos : 0<size (obscure e Z)
  · obtain ⟨q,h,z,low,_⟩ := pick pos
    have uniq (p : Sq) (zp : Z p) (small : size (e p) ≤ 2) : p=h := by
      apply Classical.byContradiction
      intro ne
      have := s.both ne
      have := s.rows _ zp
      have := s.rows _ z
      omega
    let C : Sites := fun p => e p h ∧ size (e h)=1
    have atMost : size C ≤ 2 := by
      by_cases eq : size (e h)=1
      · have := s.column _ z
        apply Nat.le_trans (size_mono (T:=col e h) fun _ t => t.1)
        omega
      have zero : size C=0 := size_zero (fun _ t => eq t.2)
      omega
    have no : size (obscure e Z) ≤ size (expand C h) := by
      apply size_mono
      rintro p ⟨r,zr,leq,away⟩
      have eq := uniq _ zr leq
      subst r
      exact away.elim (fun a => .inr a.symm) (fun t => .inl t)
    have plus := union_bound C (fun p => p=h)
    have one : size (fun p => p=h)=1 := bit_unit h
    unfold expand at no
    omega
  omega

theorem Seven.wide (s : Seven e Z U b g d F) (zg : Z g) (closed : ¬e g b)
    (room : 3 ≤ size (e g)) : final e g F := by
  let ban : Sites := fun i => e i b ∧ size (e b)≤1
  have gb := s.other zg
  have hub := s.hub
  have rb : size ban ≤ 1 := by
    by_cases thin : size (e b)≤1
    · apply Nat.le_trans (size_mono (T:=col e b) (S:=ban) fun _ h => h.1)
      have := s.balance
      omega
    rw [size_zero (S:=ban) (fun _ x => thin x.2)]
    decide
  have cap : size (obscure e Z) + size ban < size (e g) := by
    have lim := s.rare
    by_cases zero : 0<size (obscure e Z)
    · obtain ⟨p,k,zk,small,_⟩ := pick zero
      have kg : k≠g := by intro eq; subst k;omega
      have kb := s.other zk
      have := s.triple kg kb gb
      have := s.rows _ zg
      have := s.rows _ zk
      by_cases pos : 0<size ban
      · obtain ⟨r,_,thin⟩ := pick pos
        omega
      omega
    omega
  obtain ⟨j,use,ok,gate⟩ := avoid cap
  have zj := (s.dest g j use).resolve_right (fun hj => closed (hj ▸ use))
  have wide : 3 ≤ size (e j) := Nat.lt_of_not_ge
    (fun le => ok ⟨j,zj,le,.inl rfl⟩)
  apply s.select use (by have := bit_le (j=g); omega) ⟨by grind,by grind⟩
  intro h hit num
  have hg : h≠g := by
    intro eq
    subst h
    have gj : g≠j := fun a => hit.2 ⟨a.symm,a⟩
    rw [bit_true rfl,bit_false gj] at num
    omega
  rw [bit_false hg] at num
  rcases s.dest _ _ hit.1 with zh|eq
  · have hj : h≠j := by
      intro t;subst h
      rw [bit_true rfl] at num
      omega
    rw [bit_false hj] at num
    exact (ok ⟨h,zh,by omega,.inr ⟨hit.1,by omega⟩⟩).elim
  subst h
  rw [bit_false (Ne.symm (s.other zj))] at num
  exact (gate ⟨hit.1,by omega⟩).elim

theorem Seven.narrow (s : Seven e Z U b g d F) (zg : Z g) (closed : ¬e g b)
    (twoLeft : size (e g)=2) : final e g F := by
  have gb := s.other zg
  have na := s.rows g zg
  have sum := s.both gb
  have hub := s.hub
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
  have ok (q : Sq) (hq : e g q) (h : Sq) (hit : erase e g q q h)
      (tight : size (e h) = 1 + bit (h=q) + bit (h=g)) : h=g ∨ h=b ∧ d b=2 := by
    by_cases hg : h=g
    · exact .inl hg
    rw [bit_false hg] at tight
    rcases s.dest _ _ hit.1 with zh|eq
    · have := s.both hg
      have := s.rows h zh
      have := bit_le (h=q)
      omega
    have qb : q≠b := fun eq => closed (eq ▸ hq)
    subst h
    rw [bit_false (Ne.symm qb)] at tight
    exact .inr ⟨rfl,by omega⟩
  have ready : ClearHub e b g j d := ⟨by grind,by grind⟩
  by_cases concern : ∃ r, e j b ∧ d b=2 ∧ e b r ∧ F j r
  · obtain ⟨r,jb,db,br,fr⟩ := concern
    have wg : ¬U g := by
      intro t
      rw [bit_true t] at na
      omega
    have rg : r≠g := fun eq => wg (eq ▸ s.group r br)
    have out := (s.shared g zg (by omega) (.inl rfl)).2 (.inl wg) r rg br
    have rem := Attack.drop (A:=e g) use
    obtain ⟨q,hq,ne⟩ := pick (S:=without (e g) j) (by omega)
    have miss : ¬e q b := by
      intro qb
      have bound := s.balance
      have eq := (small_iff (S:=col e b)).mp (by omega) q j qb jb
      exact ne eq
    apply s.select hq (alive q hq) ⟨by grind,by grind⟩
    intro h hit tight p reached
    rcases ok q hq h hit tight with hg|⟨hb,_⟩
    · subst h
      have pj := (small_iff (S:=without (e g) q)).mp
        (by have := Attack.drop (A:=e g) hq;omega) p j
        ⟨reached.1.1,fun t => reached.1.2 ⟨rfl,t⟩⟩ ⟨use,Ne.symm ne⟩
      have jg : j≠g := fun t => closed (t ▸ jb)
      refine ⟨by grind,?_⟩
      intro bad
      have qj := (s.sym _ _).mp bad
      subst p
      have qr := s.unique fr _ qj
      exact out (qr ▸ hq)
    exact (miss (hb ▸ hit.1)).elim
  apply s.select use (alive _ use) ready
  intro h hit tight q reached
  rcases ok j use h hit tight with hg|⟨hb,db⟩
  · subst h
    have hit1 := hit.1
    have hit2 := hit.2
    grind
  subst h
  have bq := reached.1.1
  exact ⟨s.other (s.sub _ (s.group _ bq)),fun bad => concern ⟨q,hit.1,db,bq,bad⟩⟩

theorem Seven.exterior (s : Seven e Z U b g d F) (zg : Z g) : final e g F := by
  by_cases gb : e g b
  · exact s.sendB gb
  by_cases zero : size (e g)=0
  · exact s.free zg zero
  by_cases one : size (e g)=1
  · exact s.sole zg gb one
  by_cases twoLeft : size (e g)=2
  · exact s.narrow zg gb twoLeft
  exact s.wide zg gb (by omega)

#print axioms Seven.exterior

end Ring
end
end UT3.Kernel
