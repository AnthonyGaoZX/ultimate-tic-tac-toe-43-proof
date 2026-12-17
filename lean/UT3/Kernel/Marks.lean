import UT3.Kernel.SeventhB

/-! Bookkeeping for distinct visits. The field just reached has one unpaired reverse edge. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Ring
open Rim

variable {a b c f g h i j k p q r t x y z : Sq} {m n : Nat} {Z U W S T R : Sites} {v d : Profile}
    {e w F : Grid} {P : Goal}


def reverse (e : Grid) (i : Sq) := ∃ r, e i r ∧ ¬e r i

def trail (e : Grid) (Z T : Sites) (h : Sq) :=
  reverse e h ∨ e h h ∨ ∀ p, Z p → ¬T p → ¬e h p

def shared (e : Grid) (Z U T : Sites) (a b i h : Sq) :=
  (∀ p, Z p → ¬T p → (e b p ∨ ¬U p) → e h p → p=a) ∧
  (Z h → ¬U h → ¬T h → (h=i ∨ h=a) ∧ (h=i ∧ h=a ∨ ¬e h h))

def balance (e : Grid) (a i : Sq) :=
  ∀ p, size (col e p) + bit (p=i) = size (e p) + bit (p=a)

structure Marks (e : Grid) (Z U T : Sites) (a b i : Sq) (d : Profile) : Prop where
  pool : Pool e b Z T
  three : size U=3
  atI : Z i
  marked : ¬T i
  start : Z a
  src : ∀ p q, e p q → Z p ∨ p=b
  fromB : ∀ p, e b p → U p
  intoB : ∀ p, e p b → U p
  whole : ∀ p, T p → U p → e p b
  wholeI : U i → e i b
  left : size T + tally d = 6
  paid : ∀ p, Z p → size (e p) + d p + bit (¬T p ∧ p≠i) = 7 + bit (U p)
  hub : size (e b) + d b = 3
  degree : balance e a i
  past : ∀ h, Z h → d h+d b=tally d → shared e Z U T a b i h
  active : reverse e i ∨ e i i ∧ ∀ q, Z q → q≠i → T q
  route : ∀ h, Z h → h≠i → ¬e h i → trail e Z T h

theorem balance.move (s : balance e a i) (leg : e i g) : balance (erase e i g) a g := by
  intro p
  have := s p
  have := lostCol leg p
  have := lost leg p
  omega

theorem Marks.ab (s : Marks e Z U T a b i d) : a≠b := s.pool.diff s.start
theorem Marks.ib (s : Marks e Z U T a b i d) : i≠b := s.pool.diff s.atI

theorem Marks.opened (s : Marks e Z U T a b i d) (use : e i g) (zg : Z g) :
    trail (erase e i g) Z T g := by
  by_cases gi : g=i
  · subst g
    rcases s.active with ⟨r,yes,no⟩|⟨_,empty⟩
    · exact .inl ⟨r,⟨yes,by grind⟩,fun h => no h.1⟩
    right;right
    intro p zp nt
    have pi : p=i := Classical.byContradiction (fun ne => nt (empty p zp ne))
    exact fun h => h.2 ⟨rfl,pi⟩
  by_cases ret : e g i
  · exact .inl ⟨i,⟨ret,by grind⟩,fun h => h.2 ⟨rfl,rfl⟩⟩
  rcases s.route _ zg gi ret with ⟨r,yes,no⟩|gg|dry
  · exact .inl ⟨r,⟨yes,by grind⟩,fun m => no m.1⟩
  · exact .inr (.inl ⟨gg,by grind⟩)
  exact .inr (.inr fun p zp nt ok => dry p zp nt ok.1)

theorem Marks.reached (s : Marks e Z U T a b i d) (use : e i g)
    (tp : T p) (gp : e g p) : reverse (turn e i g p) p := by
  have ip : i≠p := by have := s.marked;grind
  have pb := s.pool.diff (s.pool.sub _ tp)
  by_cases eq : g=p
  · subst g
    have avail := (s.pool.fresh p i tp s.atI).1
    exact ⟨i,by unfold turn erase;grind,fun h => h.1.2 ⟨rfl,rfl⟩⟩
  have back : e p g := by
    rcases s.pool.dst i g use with zg|rfl
    · exact (s.pool.fresh p g tp zg).1
    exact (s.pool.link p tp).mpr gp
  exact ⟨g,by unfold turn erase;grind,fun h => h.2 ⟨rfl,rfl⟩⟩

theorem Marks.routed (s : Marks e Z U T a b i d) (use : e i g)
    (tp : T p) (new : T g → g=p)
    (zh : Z h) (hp : h≠p) (lost : ¬ turn e i g p h p) :
    trail (turn e i g p) Z (without T p) h := by
  have ip : i≠p := by have := s.marked;grind
  have avail := (s.pool.fresh p h tp zh).2
  by_cases hg : h=g
  · subst h
    rcases s.opened use zh with ⟨r,yes,no⟩|gg|dry
    · have rp : r≠p := by
        intro same
        subst r
        exact no ⟨(s.pool.fresh p g tp zh).1,by grind⟩
      exact .inl ⟨r,⟨yes,by grind⟩,fun m => no m.1⟩
    · exact .inr (.inl ⟨gg,by grind⟩)
    right;right
    intro q zq nt ok
    have neq : q≠p := fun t => ok.2 ⟨rfl,t⟩
    exact dry q zq (fun v => nt ⟨v,neq⟩) ok.1
  have hi : h=i := by unfold turn erase at lost;grind
  have gp : g=p := by unfold turn erase at lost;grind
  subst h g
  rcases s.active with ⟨r,yes,no⟩|⟨ii,_⟩
  · have rp : r≠p := by
      intro same
      subst r
      exact no (s.pool.fresh p i tp zh).1
    exact .inl ⟨r,by unfold turn erase;grind,fun m => no m.1.1⟩
  exact .inr (.inl (by unfold turn erase;grind))

theorem tally_next (d : Profile) (g : Sq) : tally (add g d) = tally d + 1 := by
  change tally (fun p => d p + single g p) = tally d + 1
  rw [tally_plus,total_unit]

theorem Marks.pastNext (s : Marks e Z U T a b i d) (use : e i g)
    (_tp : T p) (gp : e g p)
    (zh : Z h) (all : add g d h + add g d b = tally (add g d)) :
    shared (turn e i g p) Z U (without T p) a b p h := by
  rw [sumOne,sumOne,tally_next] at all
  have hb := s.pool.diff zh
  have old : d h+d b = tally d ∧ (g=h ∨ g=b) := by
    have := parts d hb
    by_cases hg : h=g
    · rw [bit_true hg,bit_false (by grind : b≠g)] at all
      exact ⟨by omega, .inl hg.symm⟩
    rw [bit_false hg] at all
    by_cases bg : b=g
    · rw [bit_true bg] at all
      exact ⟨by omega,.inr bg.symm⟩
    rw [bit_false bg] at all
    omega
  obtain ⟨common,past⟩ := s.past h zh old.1
  refine ⟨?_,?_⟩
  · intro q zq visit bq hq
    have ne : q≠p := by
      have := old.2
      have := hq.2
      have mb (gb : g=b) : U p := s.fromB _ (gb ▸ gp)
      rcases bq with yes|nu
      · have := yes.2
        grind
      grind
    exact common q zq (fun t => visit ⟨t,ne⟩) (bq.imp_left fun v => v.1.1) hq.1.1
  intro _ out seen
  by_cases hp : h=p
  · subst h
    have gx : g=p := old.2.resolve_right (by
      intro eq
      subst g
      -- If g=b the new target must be in U.
      exact out (s.fromB p gp))
    exact ⟨.inl rfl,.inr fun m => m.2 ⟨gx.symm,rfl⟩⟩
  obtain ⟨who,spent⟩ := past zh out (fun t => seen ⟨t,hp⟩)
  by_cases np : h=i
  · subst h
    have go : g=i := old.2.resolve_right (by intro v; subst g;exact out (s.intoB _ use))
    exact ⟨.inr (spent.resolve_right (by grind)).2, .inr fun v => v.1.2 ⟨rfl,go.symm⟩⟩
  exact ⟨.inr (who.resolve_left np),.inr fun v => (spent.resolve_left fun z => np z.1) v.1.1⟩

theorem Marks.next (s : Marks e Z U T a b i d) (use : e i g)
    (tp : T p) (new : T g → g=p) (gp : e g p) :
    Marks (turn e i g p) Z U (without T p) a b p (add g d) := by
  have zp := s.pool.sub _ tp
  have pb := s.pool.diff zp
  have ip : i≠p := by have := s.marked;grind
  have second : erase e i g g p := ⟨gp,by grind⟩
  have more (q) (tq : T q) (uq : U q) : turn e i g p q b := by
    have := s.whole _ tq uq
    have := s.marked
    unfold turn erase
    grind
  refine ⟨s.pool.next s.atI zp s.marked new use gp,s.three,zp,by simp [without],
    s.start,fun q r m => s.src _ _ m.1.1,fun q m => s.fromB _ m.1.1,
    fun q m => s.intoB _ m.1.1,fun q t => more _ t.1,more _ tp,?_,?_,?_,
    (s.degree.move use).move second,fun h => s.pastNext use tp gp,
    .inl (s.reached use tp gp),fun h => s.routed use tp new⟩
  · rw [tally_next]
    have := s.left
    have := Attack.drop tp
    omega
  · intro q zq
    have bitEq : bit (¬without T p q ∧ q≠p) = bit (¬T q ∧ q≠i)+bit (q=i) := by
      by_cases qi : q=i
      · simp [qi,without,s.marked,ip]
      rw [bit_false qi,Nat.add_zero]
      apply congrArg bit
      apply propext
      unfold without
      grind
    rw [sumOne,bitEq]
    have := s.paid _ zq
    have := lost use q
    have := lost second q
    unfold turn
    omega
  rw [sumOne]
  have := s.hub
  have low := lost use b
  rw [bit_false s.ib.symm] at low
  have := lost second b
  unfold turn
  omega

theorem Marks.finish (s : Marks e Z U T a b i d) (use : e i g)
    (done : size T=0) (m : Matching Z U b F) :
    Seven (erase e i g) Z U b g d F := by
  have all (q) : ¬ T q := fun h => (Nat.ne_of_gt (size_pos h)) done
  have moves : tally d=6 := by have := s.left;omega
  have eq := s.degree.move use
  refine ⟨m,s.pool.dst _ _ use,fun q r h => s.src _ _ h.1,fun q r h => s.pool.dst _ _ h.1,
    fun q h => s.fromB _ h.1,moves,?_,?_,?_,?_,?_,?_,?_⟩
  · intro q zq
    have h := s.paid _ zq
    have t := lost use q
    by_cases qi : q=i <;> simp [all,qi] at h t ⊢ <;> omega
  · have := s.hub
    have t := lost use b
    rw [bit_false s.ib.symm] at t
    omega
  · have h := eq b
    rw [bit_false s.ab.symm] at h
    simpa only [Nat.add_zero,eq_comm (a:=b) (b:=g)] using h
  · intro q _
    have := eq q
    have := bit_le (q=a)
    omega
  · intro q _
    have := eq q
    have := bit_le (q=g)
    omega
  · intro zg
    rcases s.opened use zg with ⟨r,yes,no⟩|gg|dry
    · exact .inl ⟨r,yes,.inr (.inl no)⟩
    · exact .inl ⟨g,gg,.inl rfl⟩
    by_cases gb : erase e i g g b
    · exact .inl ⟨b,gb,.inr (.inr rfl)⟩
    exact .inr fun q leg => dry q ((s.pool.dst _ _ leg.1).resolve_right (by grind)) (all q) leg
  intro h zh total whereG
  obtain ⟨common,history⟩ := s.past h zh (by omega)
  have outer (out : ¬U h) : h=a ∧ ¬erase e i g h h := by
    obtain ⟨who,spent⟩ := history zh out (all _)
    by_cases hi : h=i
    · subst h
      have go : g=i := whereG.resolve_right (by intro v; subst g;exact out (s.intoB _ use))
      exact ⟨(spent.resolve_right (by grind)).2,fun v => v.2 ⟨rfl,go.symm⟩⟩
    exact ⟨who.resolve_left hi,fun v => (spent.resolve_left fun z => hi z.1) v.1⟩
  refine ⟨fun out => (outer out).2,?_⟩
  intro cond j jh bj hj
  have ha : h=a := cond.elim (fun o => (outer o).1)
    (fun pair => common _ zh (all _) (.inl pair.1.1) pair.2.1)
  exact jh ((common j (m.sub _ (s.fromB _ bj.1)) (all _) (.inl bj.1) hj.1).trans ha.symm)

theorem spokeCount (s : Matching (others a b) U b F) (zi : others a b i) :
    size (wheel a b U i) = 7 + bit (U i) := by
  have ib := zi.2
  have main : size (fun j => wheel a b U i j ∧ j≠b) = 7 := by
    rw [←s.seven]
    apply size_eq
    unfold wheel others at *
    grind
  have rest : wheel a b U i b ↔ U i := by unfold wheel others;grind
  have := size_decomp (wheel a b U i) b
  rw [main,propext rest] at this
  exact this.symm

theorem start (ab : a≠b) (s : Matching (others a b) U b F) (zi : others a b i) :
    Marks (wheel a b U) (others a b) U (without (others a b) i) i b i nilV := by
  have nb : ¬U b := fun v => s.nb (s.sub b v)
  have emb := s.sub
  have src (p q) (leg : wheel a b U p q) : others a b p ∨ p=b := by
    unfold wheel at leg
    grind
  have pred (p) : wheel a b U b p ↔ U p := by
    unfold wheel others
    grind
  refine ⟨newPool ab s.sub,s.three,zi,by simp [without],zi,src,fun p t => (pred _).mp t,
    ?_,fun p _ u => .inr (.inr ⟨rfl,u⟩),fun u => .inr (.inr ⟨rfl,u⟩),?_,?_,?_,?_,?_,
    .inr ⟨.inl ⟨zi,zi⟩,fun q zq qi => ⟨zq,qi⟩⟩,?_⟩
  · intro p h
    unfold wheel others at h
    grind
  · have := Attack.drop zi
    rw [s.seven] at this
    simp [nilV,tally]
    omega
  · intro p zp
    have na : ¬(¬without (others a b) i p ∧ p≠i) := fun x => x.1 ⟨zp,x.2⟩
    simp [nilV,na,spokeCount s zp]
  · rw [size_eq pred,s.three];rfl
  · intro p
    have eq : size (col (wheel a b U) p) = size (wheel a b U p) := by
      apply size_eq
      unfold col wheel
      grind
    rw [eq]
  · intro h zh _
    constructor
    · intro p zp nt _ _
      exact Classical.byContradiction fun ne => nt ⟨zp,ne⟩
    intro _ _ nt
    have hi : h=i := Classical.byContradiction fun ne => nt ⟨zh,ne⟩
    exact ⟨.inl hi,.inl ⟨hi,hi⟩⟩
  intro h zh _ no
  exact (no (.inl ⟨zh,zi⟩)).elim

end Ring
end
end UT3.Kernel
