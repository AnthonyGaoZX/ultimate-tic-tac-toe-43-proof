import UT3.Kernel.Rivals

/-! One hostile target remains after X's eighth visit. Check row capacities including full destinations. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Ring
open Rim

variable {a b c f g h i j k p q r t x y z : Sq} {m n : Nat} {Z U W S T R : Sites} {v d : Profile}
    {e w F : Grid} {P : Goal}


def after8 (e : Grid) (g j i h : Sq) := erase (erase e g j) i h
def final (e : Grid) (g : Sq) (F : Grid) := Defend 2 e (aim e g) (LastTwo F)

structure Eighth (e : Grid) (g j i h : Sq) : Prop where
  pick : e g j
  act : allows (aim (erase e g j) j) i
  hit : erase e g j i h

theorem Eighth.loss (u : Eighth e g j i h) (t : Sq) :
    size (after8 e g j i h t) + bit (t=i) + bit (t=g) = size (e t) := by
  unfold after8
  rw [lost u.hit,lost u.pick]

theorem Eighth.whenOpen (u : Eighth e g j i h) (left : 0<size (erase e g j j)) : i=j := by
  obtain ⟨q,hq⟩ := UT3.Kernel.pick left
  have := u.act
  rw [aim_open hq,allows_some] at this
  exact this.symm

theorem Eighth.chosen (u : Eighth e g j i h) (left : bit (j=g)<size (e j)) : i=j :=
  u.whenOpen (by have := lost u.pick j;omega)

theorem Eighth.low (u : Eighth e g j i h) (eq : i=j) :
    size (e h) ≤ size (after8 e g j i h h)+1 := by
  have := u.loss h
  have never := u.hit.2
  by_cases hi : h=i
  · have hg : h≠g := by grind
    rw [bit_false hg] at this
    have := bit_le (h=i)
    omega
  rw [bit_false hi] at this
  have := bit_le (h=g)
  omega

theorem Eighth.diff (u : Eighth e g j i h) (ig : i≠g) :
    size (e h) ≤ size (after8 e g j i h h)+1 := by
  have := u.loss h
  by_cases hi : h=i
  · have hg : h≠g := by grind
    rw [bit_false hg,bit_true hi] at this
    omega
  rw [bit_false hi] at this
  have := bit_le (h=g)
  omega

theorem Eighth.minimum (u : Eighth e g j i h) (p : Sq) :
    size (e p) ≤ size (after8 e g j i h p)+2 := by
  have := u.loss p
  have := bit_le (p=i)
  have := bit_le (p=g)
  omega

theorem Seven.total (s : Seven e Z U b g d F) (q : Sq) : d q ≤ 6 :=
  s.turns ▸ part d q

theorem Seven.both (s : Seven e Z U b g d F) (pq : p≠q) : d p + d q ≤ 6 :=
  s.turns ▸ parts d pq

theorem Seven.triple (s : Seven e Z U b g d F) (pq : p≠q) (pr : p≠r) (qr : q≠r) :
    d p + d q + d r ≤ 6 := s.turns ▸ threeParts d pq pr qr

theorem Seven.crowded (s : Seven e Z U b g d F) (u : Eighth e g j i h)
    (zp : Z p) (full : size (after8 e g j i h p)=0) : 4 + bit (U p) ≤ d p := by
  have := s.rows _ zp
  have := u.minimum p
  omega

theorem Seven.oneFull (s : Seven e Z U b g d F) (u : Eighth e g j i h) :
    size (fun p => Z p ∧ size (after8 e g j i h p)=0) ≤ 1 := by
  apply small_iff.mpr
  rintro p q ⟨zp,ep⟩ ⟨zq,eq⟩
  apply Classical.byContradiction
  intro ne
  have := s.both ne
  have := s.crowded u zp ep
  have := s.crowded u zq eq
  omega

theorem Seven.hubRoom (s : Seven e Z U b g d F) (u : Eighth e g j i h)
    (ij : i=j) (openB : after8 e g j i h p b) :
    0<size (after8 e g j i h b) := by
  subst i
  have atB := s.balance
  have x := lostCol u.pick b
  have y := lostCol u.hit b
  have left := size_pos (S:=col (after8 e g j j h) b) (p:=p) openB
  have z := u.loss b
  unfold after8 at *
  rw [show (g=b)=(b=g) from propext eq_comm] at atB
  omega

def ClearHub (e : Grid) (b g j : Sq) (d : Profile) :=
  (e g b → j=b) ∧ (g=b → d b=0 → 2≤size (e j))

theorem Seven.openLast (s : Seven e Z U b g d F) (u : Eighth e g j i h)
    (clear : ClearHub e b g j d) (hit : after8 e g j i h h p) (zp : Z p)
    (tiny : size (after8 e g j i h h) ≤ 2)
    (gap : size (e h) ≤ size (after8 e g j i h h)+1) :
    0<size (after8 e g j i h p) := by
  apply Nat.pos_of_ne_zero
  intro full
  have hp : h≠p := by
    have := size_pos hit
    grind
  have crowded := s.crowded u zp full
  rcases s.source _ _ hit.1.1 with zh|eq
  · have := s.rows _ zh
    have := s.both hp
    omega
  subst h
  have up := s.group _ hit.1.1
  have pb := s.other zp
  have nb := s.nb
  have ib : i≠b := by
    intro eq
    subst i
    exact nb (s.sub _ (s.group _ u.hit.1))
  have a := s.rows _ zp
  have left := s.hub
  have both := s.both pb
  have lo := u.loss p
  have lh := u.loss b
  rw [bit_true up] at a
  rw [bit_false (Ne.symm ib)] at lh
  by_cases bg : b=g
  · subst g
    rw [bit_true rfl] at lh
    rw [bit_false pb] at lo
    have := bit_le (p=i)
    have ip : i=p := by
      apply Classical.byContradiction
      intro ne
      rw [bit_false (Ne.symm ne)] at lo
      omega
    have db : d b=0 := by omega
    have cj := clear.2 rfl db
    have ij := u.chosen (by have := bit_le (j=b); omega)
    subst j
    subst i
    omega
  rw [bit_false bg] at lh
  have pg : p=g := by
    apply Classical.byContradiction
    intro ne
    rw [bit_false ne] at lo
    have := bit_le (p=i)
    omega
  have pi : p=i := by
    apply Classical.byContradiction
    intro ne
    rw [bit_false ne] at lo
    have := bit_le (p=g)
    omega
  have jb := clear.1 (by rw [←pg,pi]; exact u.hit.1)
  exact u.hit.2 ⟨by grind,jb.symm⟩

def CanUseB (w : Grid) (b : Sq) := ∀ p, w p b → 0<size (w b)

theorem Seven.generous (s : Seven e Z U b g d F) (u : Eighth e g j i h)
    (hub : CanUseB (after8 e g j i h) b)
    (legal : allows (aim (after8 e g j i h) h) q)
    (t : 3 ≤ size (after8 e g j i h q)) : Shot (after8 e g j i h) h (F i) := by
  let w := after8 e g j i h
  have om := s.oneFull u
  have degree := s.degree i
  obtain ⟨r,use,safe,good⟩ := avoid (R:=w q) (S:=F i)
    (T:=fun p => Z p ∧ size (w p)=0) (by unfold w;omega)
  have pos : 0<size (w r) := by
    rcases s.dest q r use.1.1 with zr|rfl
    · exact Nat.pos_of_ne_zero (fun z => good ⟨zr,z⟩)
    exact hub q use
  have ok := lost use r
  have enough : 0<size (erase w q r r) := by
    by_cases eq : r=q
    · subst r; rw [bit_true rfl] at ok; unfold w at ok ⊢; omega
    rw [bit_false eq] at ok
    omega
  exact ⟨q,r,legal,use,safe,pick enough⟩

theorem Seven.fullShot (s : Seven e Z U b g d F) (u : Eighth e g j i h)
    (hub : CanUseB (after8 e g j i h) b)
    (dry : size (after8 e g j i h h)=0) : Shot (after8 e g j i h) h (F i) := by
  obtain ⟨q,zq,cheap⟩ : ∃ q, Z q ∧ d q = 0 := by
    apply Classical.byContradiction
    intro bad
    have le : size Z ≤ tally d := by
      apply tally_le
      intro q
      by_cases zq : Z q
      · rw [bit_true zq]
        have non : d q ≠ 0 := fun n => bad ⟨q,zq,n⟩
        omega
      rw [bit_false zq]
      exact Nat.zero_le _
    rw [s.seven,s.turns] at le
    omega
  have t : 3 ≤ size (after8 e g j i h q) := by
    have := s.rows q zq
    have := u.minimum q
    omega
  exact s.generous u hub (.inl (aim_empty (empty_of_zero dry))) t

theorem Seven.shot (s : Seven e Z U b g d F) (u : Eighth e g j i h)
    (clear : ClearHub e b g j d)
    (hub : CanUseB (after8 e g j i h) b)
    (gap : size (e h) ≤ size (after8 e g j i h h)+1)
    (last : (size (after8 e g j i h h) = 1) →
      ∀ q, after8 e g j i h h q → q≠h ∧ ¬F i q) :
    Shot (after8 e g j i h) h (F i) := by
  by_cases large : 3 ≤ size (after8 e g j i h h)
  · obtain ⟨p,hp⟩ := pick (Nat.lt_of_lt_of_le (by decide) large)
    exact s.generous u hub (.inr (aim_open hp)) large
  by_cases dead : size (after8 e g j i h h)=0
  · exact s.fullShot u hub dead
  obtain ⟨r,use,ne,safe⟩ : ∃ r, after8 e g j i h h r ∧
      (size (after8 e g j i h h)=1 → r≠h) ∧ ¬F i r := by
    by_cases one : size (after8 e g j i h h)=1
    · obtain ⟨r,use⟩ := pick (S:=after8 e g j i h h) (by omega)
      exact ⟨r,use,fun _ => (last one r use).1,(last one r use).2⟩
    obtain ⟨r,use,ok⟩ := choose_outside (S:=after8 e g j i h h) (T:=F i)
      (by have := s.degree i;omega)
    exact ⟨r,use,by grind,ok⟩
  have pos : 0 < size (after8 e g j i h r) := by
    rcases s.dest h r use.1.1 with zr|rfl
    · exact s.openLast u clear use zr (by omega) gap
    exact hub h use
  apply Shot.fromHere use safe
  have ok := lost use r
  apply pick
  by_cases eq : r=h
  · subst r; rw [bit_true rfl] at ok
    have z : size (after8 e g j i h h)≠1 := fun y => ne y rfl
    omega
  rw [bit_false eq] at ok
  omega

def Answer (e : Grid) (g j : Sq) (F : Grid) : Prop :=
  ∀ h, erase e g j j h →
    size (e h) = 1 + bit (h=j) + bit (h=g) →
      ∀ q, after8 e g j j h h q → q≠h ∧ ¬F j q

theorem Seven.select (s : Seven e Z U b g d F)
    (leg : e g j) (live : bit (j=g)<size (e j))
    (clear : ClearHub e b g j d) (singles : Answer e g j F) : final e g F := by
  apply Plan.tail s.toMatching
  refine ⟨g,j,.inr (aim_open leg),leg,?_⟩
  intro i h act hit
  have t : Eighth e g j i h := ⟨leg,act,hit⟩
  have ij := t.chosen live
  subst i
  apply s.shot t clear (fun _ => s.hubRoom t rfl) (t.low rfl)
  intro one
  have count := t.loss h
  rw [one] at count
  exact singles _ hit count.symm

/-- If the chosen field has no rival, X's ninth move can be arbitrary. -/
theorem Seven.spare (s : Seven e Z U b g d F)
    (active : allows (aim e g) p) (leg : e p j) (live : bit (j=p)<size (e j))
    (cold : ∀ q, ¬F j q) : final e g F := by
  intro B O
  have openJ : 0<size (erase e p j j) := by have := lost leg j; omega
  have play := O.send active leg (pick openJ)
  rcases play.at with done|⟨h,hit,more⟩
  · exact ⟨nilV,done,b,b,s.noneB b,fun _ => Nat.zero_le _⟩
  obtain ⟨r,zr,cheap⟩ : ∃ r, Z r ∧ d r=0 := by
    apply Classical.byContradiction
    intro bad
    have le : size Z ≤ tally d := by
      apply tally_le
      intro q
      by_cases zq : Z q
      · rw [bit_true zq]
        have non : d q ≠ 0 := fun n => bad ⟨q,zq,n⟩
        omega
      rw [bit_false zq];exact Nat.zero_le _
    rw [s.seven,s.turns] at le
    omega
  have wide : 0<size (erase (erase e p j) j h r) := by
    have := lost leg r
    have := lost hit r
    have := bit_le (r=p)
    have := bit_le (r=j)
    have := s.rows _ zr
    omega
  obtain ⟨t,rt⟩ := pick wide
  obtain ⟨w,l,X⟩ := Rim.Race.any rt more
  obtain ⟨v,hv,x,cap⟩ := short (by decide : 1≤1) _ X
  refine ⟨add j v,hv,j,x,cold x,?_⟩
  intro q
  rw [sumOne]
  by_cases qx : q=x
  · rw [bit_true qx]; have := (cap q).1; omega
  rw [(cap q).2 qx]
  omega

end Ring
end
end UT3.Kernel
