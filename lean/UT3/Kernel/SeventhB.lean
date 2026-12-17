import UT3.Kernel.Seventh

/-! The two last visits when O must respond in b. Distinguish one, two and three remaining exits. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Ring
open Rim

variable {a b c f g h i j k p q r t x y z : Sq} {m n : Nat} {Z U W S T R : Sites} {v d : Profile}
    {e w F : Grid} {P : Goal}


theorem Seven.hubDest (s : Seven e Z U b b d F) (use : e b j) :
    j≠b ∧ 0<size (e j) := by
  have g := s.group _ use
  have zj := s.sub _ g
  have := s.total j
  have m := s.rows j zj
  rw [bit_true g] at m
  exact ⟨s.other zj,by omega⟩

def Need (e F : Grid) (b j : Sq) : Prop :=
  ∀ h, h≠b → e j h → size (e h)=1+bit (h=j) →
    ∀ q, e h q → (h≠j ∨ q≠h) → q≠h ∧ ¬F j q

theorem Seven.fromB (s : Seven e Z U b b d F) (use : e b j)
    (wide : d b=0 → 2≤size (e j))
    (hub : e j b → d b=1 → ∀ p, e b p → p≠j → ¬F j p)
    (plain : Need e F b j) : final e b F := by
  obtain ⟨jb,live⟩ := s.hubDest use
  apply s.select use (by rw [bit_false jb];exact live) ⟨fun v => (s.notBB v).elim,fun _ => wide⟩
  intro h hit num p step
  by_cases hb : h=b
  · subst h
    rw [bit_true rfl,bit_false (Ne.symm jb)] at num
    have := s.hub
    have bp := step.1.1
    exact ⟨(s.hubDest bp).1,hub hit.1 (by omega) p bp (fun y => step.1.2 ⟨rfl,y⟩)⟩
  rw [bit_false hb, Nat.add_zero] at num
  exact plain h hb hit.1 num p step.1.1 (by have := step.2;grind)

theorem Seven.deep (s : Seven e Z U b b d F) (use : e b j)
    (hb : h≠b) (jh : e j h) (tight : size (e h)=1+bit (h=j)) :
    Z h ∧ 5 ≤ d h ∧ d b ≤ 1 ∧ (d b=1 → U h → h=j) := by
  have zh := (s.dest j h jh).resolve_right hb
  have ht := s.rows h zh
  have sum := s.both hb
  by_cases hj : h=j
  · subst h
    rw [bit_true (s.group _ use)] at ht
    rw [bit_true rfl] at tight
    exact ⟨zh,by omega,by omega,fun _ _ => rfl⟩
  rw [bit_false hj] at tight
  exact ⟨zh,by omega,by omega,fun one uh => by rw [bit_true uh] at ht;omega⟩

theorem Seven.pickB (s : Seven e Z U b b d F) (few : d b≤1) :
    ∃ j, e b j ∧ 2 ≤ size (e j) ∧ Need e F b j := by
  have roomy := s.hub
  by_cases busy : ∃ h, Z h ∧ 5≤d h
  · obtain ⟨h,zh,hi⟩ := busy
    have hb := s.other zh
    have load := s.rows h zh
    have same (r : Sq) (high : 5≤d r) : r=h := by
      apply Classical.byContradiction
      intro ne
      have := s.both ne
      omega
    have big (i : Sq) (bi : e b i) (ne : i≠h) : 2 ≤ size (e i) := by
      have u := s.group i bi
      have hz := s.rows _ (s.sub _ u)
      have := s.both ne
      omega
    have trivialCase (j : Sq) (use : e b j) (ne : j≠h) (cond : size (e h) ≠ 1 ∨ ¬ e j h) :
        Need e F b j := by
      intro r rb jr num
      have rh := same r (s.deep use rb jr num).2.1
      subst r
      rw [bit_false (Ne.symm ne),Nat.add_zero] at num
      grind
    by_cases small : size (e h)=1
    · have all : d h + d b ≤ 6 := s.both hb
      have edgeIf : d b=1 → ¬U h := by
        intro one high
        rw [bit_true high] at load
        omega
      by_cases loop : e h h
      · have db : d b=0 := by
          by_cases zero : d b=0
          · exact zero
          have never := edgeIf (by omega)
          exact ((s.shared h zh (by omega) (.inr rfl)).1 never loop).elim
        have limit := s.column h zh
        obtain ⟨j,bj,nj⟩ := choose_outside (T:=col e h) (S:=e b) (by omega)
        have jh : j≠h := fun x => nj (by subst j;exact loop)
        exact ⟨j,bj,big j bj jh,trivialCase j bj jh (.inr nj)⟩
      obtain ⟨r,hr⟩ := pick (S:=e h) (by omega)
      obtain ⟨j,bj,ne,safe⟩ : ∃ j, e b j ∧ j≠h ∧ ¬F r j := by
        have lim := s.degree r
        by_cases zero : d b=0
        · exact avoid (S:=fun x => x=h) (T:=F r) (R:=e b)
            (by rw [show size (fun x => x=h)=1 from bit_unit _]; omega)
        obtain ⟨p,bp,ok⟩ := choose_outside (S:=e b) (T:=F r) (by omega)
        have im := edgeIf (by omega)
        exact ⟨p,bp,fun y => im (y ▸ s.group p bp),ok⟩
      refine ⟨j,bj,big j bj ne,?_⟩
      intro t tb jt num q tq _
      have th := same _ (s.deep bj tb jt num).2.1
      subst t
      have qr := (small_iff (S:=e h)).mp (by omega) q r tq hr
      subst q
      exact ⟨fun y => loop (y ▸ hr),fun y => safe ((s.sym _ _).mp y)⟩
    obtain ⟨j,use,ne⟩ := choose_outside (T:=fun x => x=h) (S:=e b)
      (by rw [show size (fun x => x=h)=1 from bit_unit _]; omega)
    exact ⟨j,use,big j use ne,trivialCase j use ne (.inl small)⟩
  obtain ⟨j,bj⟩ := pick (S:=e b) (by omega)
  have zj := s.sub _ (s.group _ bj)
  have dj : d j<5 := Nat.lt_of_not_ge fun t => busy ⟨j,zj,t⟩
  have := s.rows _ zj
  refine ⟨j,bj,by omega,?_⟩
  intro h hb jh tight
  obtain ⟨zh,high,_⟩ := s.deep bj hb jh tight
  exact (busy ⟨h,zh,high⟩).elim

theorem Seven.matched (s : Seven e Z U b b d F) (one : d b=1)
    (bj : e b j) (bq : e b q) (ne : j≠q) (danger : F j q)
    (miss : ¬e j b) : final e b F := by
  apply s.fromB bj (by omega) (by grind)
  intro h hb jh num r hr diff
  obtain ⟨zh,high,_,eq⟩ := s.deep bj hb jh num
  have sum := s.both hb
  obtain ⟨notLoop,shared⟩ := s.shared h zh (by omega) (.inr rfl)
  have qh : q≠h := by
    intro same
    subst q
    exact ne (eq one (s.group _ bq)).symm
  have distinct : r≠h := by
    intro same
    subst r
    by_cases uh : U h
    · exact (diff.resolve_left (fun v => v (eq one uh))) rfl
    exact notLoop uh hr
  have outside : ¬U h ∨ e b h ∧ e h h := by
    by_cases uh : U h
    · have := eq one uh; grind
    exact .inl uh
  have no := shared outside q qh bq
  exact ⟨distinct,fun bad => no ((s.unique danger _ bad) ▸ hr)⟩

theorem Seven.fromHub (s : Seven e Z U b b d F) : final e b F := by
  have num := s.hub
  have bal := s.balance
  rw [bit_true rfl] at bal
  by_cases big : d b ≥ 2
  · obtain ⟨j,bj⟩ := pick (S:=e b) (by omega)
    apply s.fromB bj (by omega) (by omega)
    intro h hb jh tight
    have := (s.deep bj hb jh tight).2.2.1
    omega
  obtain ⟨j,bj,safe,ok⟩ := s.pickB (by omega)
  by_cases worry : ∃ q, e j b ∧ d b = 1 ∧ e b q ∧ q≠j ∧ F j q
  · obtain ⟨q,jb,one,bq,ne,bad⟩ := worry
    have miss : ¬ e q b := fun hit =>
      ne ((small_iff (S:=col e b)).mp (by omega) q j hit jb)
    exact s.matched one bq bj ne ((s.sym _ _).mp bad) miss
  exact s.fromB bj (fun _ => safe) (fun jb one q bq ne bad =>
    worry ⟨q,jb,one,bq,ne,bad⟩) ok

theorem Seven.close (s : Seven e Z U b g d F) : final e g F := by
  rcases s.atG with h|eq
  · exact s.exterior h
  subst g
  exact s.fromHub

#print axioms Seven.close

end Ring
end
end UT3.Kernel
