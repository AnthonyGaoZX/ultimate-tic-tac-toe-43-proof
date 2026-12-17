import UT3.Kernel.Fourth

/-! A second nine-visit lemma. When b was taken on a perimeter line, every dangerous pair crosses to the parallel line. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Stripe
open Rim Ring

variable {a b c f g h i j k p q r t x y z : Sq} {m n : Nat} {Z U W S T R : Sites} {v d : Profile}
    {e w F : Grid} {P : Goal}


def blank : Grid := fun _ _ => False

/-- On distinct exterior labels the pairs are bipartite. One label off
the spokes may be paired with itself. -/
structure Parallel (Z U : Sites) (b : Sq) (F : Grid) : Prop where
  base : Matching Z U b blank
  sym : Sym F
  degree : ∀ i, size (F i) ≤ 2
  noneB : ∀ i, ¬ F b i
  within : ∀ i j, U i → U j → ¬ F i j
  same : ∀ i j, Z i → Z j → ¬U i → ¬U j → i≠j → ¬ F i j
  cold : ∃ p q, U p ∧ Z q ∧ p≠q ∧ (∀ y, ¬F p y) ∧ (∀ y, ¬F q y)

theorem Parallel.notB (s : Parallel Z U b F) (i) : ¬F i b :=
  fun t => s.noneB i ((s.sym _ _).mp t)

theorem Parallel.pair (s : Parallel Z U b F) (sub : ∀ i, S i → Z i) (cnt : 3≤size S) :
    ∃ i j, S i ∧ S j ∧ i≠j ∧ ¬F i j := by
  have num := partition S U
  by_cases twoU : 1 < size (fun i => S i ∧ U i)
  · have no := Nat.not_le.mpr twoU
    rw [small_iff] at no
    apply Classical.byContradiction
    intro none
    apply no
    intro i j x y
    exact Classical.byContradiction fun ne =>
      none ⟨i,j,x.1,y.1,ne,s.within i j x.2 y.2⟩
  have no : ¬size (fun i => S i ∧ ¬U i)≤1 := by omega
  rw [small_iff] at no
  apply Classical.byContradiction
  intro none
  apply no
  intro i j x y
  exact Classical.byContradiction fun ne =>
    none ⟨i,j,x.1,y.1,ne,s.same i j (sub _ x.1) (sub _ y.1) x.2 y.2 ne⟩

theorem Parallel.tail (s : Parallel Z U b F) (plan : Plan e g F) : final e g F := by
  intro B O
  obtain ⟨r,j,act,leg,reply⟩ := plan
  rcases (O.2 r j act leg).open with stop|⟨i,h,allow,ih,O'⟩
  · exact ⟨nilV,stop,b,b,s.noneB b,fun _ => Nat.zero_le _⟩
  exact (reply i h allow ih).one O'

/-- Positions just before O chooses the eighth target. -/
structure Table (e : Grid) (Z U : Sites) (b g : Sq) (d : Profile) (F : Grid)
    : Prop extends Seven e Z U b g d blank where
  rel : Parallel Z U b F
  intoB : ∀ p, e p b → U p
  diagonal : ∀ p, U p → e p b ∨ e p p
  road : 0 < d b → ∀ p, Z p → ¬U p → ∃ q, U q ∧ e p q
  sealed : ∀ p, U p → g=b → d p+d b=6 → e b p → e p p →
    ∀ q, e p q → U q ∨ q=b

theorem twoBits (i j p : Sq) (ne : i≠j) : bit (i=p)+bit (j=p) ≤ 1 := by
  by_cases ip : i=p
  · rw [bit_true ip,bit_false (by grind : j≠p)];decide
  rw [bit_false ip,Nat.zero_add]
  exact bit_le _

theorem Table.remain (s : Table e Z U b g d F) (u : Eighth e g j i h)
    (zp : Z p) (zq : Z q) (ne : p≠q) :
    4 ≤ size (after8 e g j i h p)+size (after8 e g j i h q) := by
  have := s.rows p zp
  have := s.rows q zq
  have := s.both ne
  have := u.loss p
  have := u.loss q
  have := twoBits _ _ i ne
  have := twoBits _ _ g ne
  omega

theorem Table.atHub (s : Table e Z U b g d F) (u : Eighth e g j i b)
    (left : 0<size (after8 e g j i b b)) : Shot (after8 e g j i b) b (F i) := by
  let w := after8 e g j i b
  have ui := s.intoB i u.hit.1
  have choose (p : Sq) (use : w b p) (live : 0<size (w p)) : Shot w b (F i) :=
    Shot.go use (s.rel.within _ _ ui (s.group _ use.1.1))
      (s.other (s.sub _ (s.group _ use.1.1))) live
  by_cases wide : 1 < size (w b)
  · obtain ⟨p,use,ok⟩ := choose_outside (S:=w b) (T:=fun p => Z p ∧ size (w p)=0)
      (Nat.lt_of_le_of_lt (s.oneFull u) wide)
    exact choose p use (Nat.pos_of_ne_zero (fun m => ok ⟨s.sub _ (s.group _ use.1.1),m⟩))
  obtain ⟨p,use⟩ := pick left
  have up := s.group _ use.1.1
  have zp := s.sub _ up
  have pb := s.other zp
  have first := s.rows p zp
  rw [bit_true up] at first
  have := s.both pb
  have := s.hub
  have := twoBits _ _ i pb
  have := twoBits _ _ g pb
  have := u.loss b
  have := u.loss p
  unfold w at *
  exact choose p use (by omega)

theorem Table.generous (s : Table e Z U b g d F) (u : Eighth e g j i h)
    (hub : CanUseB (after8 e g j i h) b)
    (legal : allows (aim (after8 e g j i h) h) q)
    (t : 4 ≤ size (after8 e g j i h q)) : Shot (after8 e g j i h) h (F i) := by
  let w := after8 e g j i h
  have om := s.oneFull u
  have degree := s.rel.degree i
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

theorem Table.fullShot (s : Table e Z U b g d F) (u : Eighth e g j i h)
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
  have t : 4 ≤ size (after8 e g j i h q) := by
    have := s.rows q zq
    have := u.minimum q
    omega
  exact s.generous u hub (.inl (aim_empty (empty_of_zero dry))) t


def Good (w : Grid) (i h : Sq) (F : Grid) :=
  ∃ q, w h q ∧ ¬F i q ∧ (size (w h)=1 → q≠h)

theorem Table.shot (s : Table e Z U b g d F) (u : Eighth e g j i h)
    (hub : CanUseB (after8 e g j i h) b)
    (few : Z h → 0<size (after8 e g j i h h) → size (after8 e g j i h h) ≤ 2 →
      Good (after8 e g j i h) i h F) :
    Shot (after8 e g j i h) h (F i) := by
  let w := after8 e g j i h
  by_cases dry : size (w h)=0
  · exact s.fullShot u hub dry
  have left : 0<size (w h) := by omega
  rcases s.dest _ _ u.hit.1 with zh|hb
  case inr => subst h; exact s.atHub u left
  by_cases wide : 4 ≤ size (w h)
  · obtain ⟨p,hp⟩ := pick left
    exact s.generous u hub (.inr (aim_open hp)) wide
  have ok : Good w i h F := by
    by_cases low : size (w h) ≤ 2
    · exact few zh left low
    obtain ⟨q,use,safe⟩ := choose_outside (T:=F i) (S:=w h)
      (by have := s.rel.degree i;omega)
    exact ⟨q,use,safe,by omega⟩
  obtain ⟨q,use,safe,ne⟩ := ok
  apply Shot.fromHere use safe
  have cnt := lost use q
  apply pick
  by_cases qh : q=h
  · subst q
    rw [bit_true rfl] at cnt
    have more : size (w h)≠1 := fun v => ne v rfl
    omega
  rw [bit_false qh] at cnt
  rcases s.dest _ _ use.1.1 with zq|qb
  · have both : 4 ≤ size (w q) + size (w h) := s.remain u zq zh qh
    omega
  subst q
  have := hub h use
  unfold w at *
  omega

theorem Table.select (s : Table e Z U b g d F)
    (leg : e g j) (live : bit (j=g)<size (e j))
    (few : ∀ h, erase e g j j h → Z h →
      0<size (after8 e g j j h h) → size (after8 e g j j h h) ≤ 2 →
      Good (after8 e g j j h) j h F) : final e g F := by
  apply s.rel.tail
  refine ⟨g,j,.inr (aim_open leg),leg,?_⟩
  intro i h act hit
  have u : Eighth e g j i h := ⟨leg,act,hit⟩
  have ij := u.chosen live
  subst i
  exact s.shot u (fun _ => s.hubRoom u rfl) (few _ hit)

/-- If the chosen field has no rival, X's ninth move can be arbitrary. -/
theorem Table.spare (s : Table e Z U b g d F)
    (active : allows (aim e g) p) (leg : e p j) (live : bit (j=p)<size (e j))
    (cold : ∀ q, ¬F j q) : final e g F := by
  intro B O
  have openJ : 0<size (erase e p j j) := by have := lost leg j; omega
  have play := O.send active leg (pick openJ)
  rcases play.at with done|⟨h,hit,more⟩
  · exact ⟨nilV,done,b,b,s.rel.noneB b,fun _ => Nat.zero_le _⟩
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


end Stripe
end
end UT3.Kernel
