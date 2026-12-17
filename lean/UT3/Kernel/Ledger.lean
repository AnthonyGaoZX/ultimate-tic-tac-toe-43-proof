import UT3.Kernel.Spokes

/-! The first visit to b gives two distinct spoke labels. No off-spoke row can lose both corresponding cells. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Ring
open Rim

variable {a b c f g h i j k p q r t x y z : Sq} {m n : Nat} {Z U W S T R : Sites} {v d : Profile}
    {e w F : Grid} {P : Goal}


structure Ledger (e : Grid) (Z U T : Sites) (b i : Sq) (d : Profile) : Prop where
  diag : ∀ q, U q → e q b ∨ e q q
  loop : U i → e i i
  linked : 0<d b → ∃ p q, U p ∧ U q ∧ p≠q ∧ ¬T p ∧ ¬T q ∧
    ∀ h, Z h → ¬U h → (e h p ∨ e h q) ∧ (T h ∨ h=i → e h p ∧ e h q)

theorem Ledger.first (s : Matching (others a b) U b F) :
    Ledger (wheel a b U) (others a b) U (without (others a b) i) b i nilV := by
  exact ⟨fun _ u => .inl (.inr (.inr ⟨rfl,u⟩)),fun ui => .inl ⟨s.sub _ ui,s.sub _ ui⟩,
    fun pos => (Nat.lt_irrefl _ pos).elim⟩

theorem Ledger.firstB (s : Marks e Z U T a b i d) (leg : e i b)
    (tp : T p) (bp : e b p) :
    ∃ q r, U q ∧ U r ∧ q≠r ∧ ¬without T p q ∧ ¬without T p r ∧
      ∀ h, Z h → ¬U h → (turn e i b p h q ∨ turn e i b p h r) ∧
        (without T p h ∨ h=p → turn e i b p h q ∧ turn e i b p h r) := by
  have ui := s.intoB _ leg
  have up := s.fromB _ bp
  have ni := s.marked
  refine ⟨i,p,ui,up,by grind,fun t => ni t.1,fun t => t.2 rfl,?_⟩
  intro h zh nu
  have hb := s.pool.diff zh
  have hp : turn e i b p h p := ⟨⟨(s.pool.fresh _ _ tp zh).2,by grind⟩,by grind⟩
  refine ⟨.inr hp,fun th => ⟨?_,hp⟩⟩
  have fresh : T h := th.elim And.left (fun eq => eq.symm ▸ tp)
  exact ⟨⟨(s.pool.fresh _ _ fresh s.atI).1,by grind⟩,by grind⟩

theorem Ledger.next (h : Ledger e Z U T b i d) (s : Marks e Z U T a b i d)
    (leg : e i g) (tp : T p) (gp : e g p) (fresh : U p → g≠p) :
    Ledger (turn e i g p) Z U (without T p) b p (add g d) := by
  have ni := s.marked
  have zp := s.pool.sub _ tp
  have pb := s.pool.diff zp
  refine ⟨?_,?_,?_⟩
  · intro q uq
    have ib := s.ib
    have keep := h.diag q uq
    have available (qi : q=i) : e q b ∧ e q q := by
      subst q
      exact ⟨s.wholeI uq,h.loop uq⟩
    unfold turn erase
    grind
  · intro up
    exact ⟨⟨(s.pool.fresh _ _ tp zp).1,by grind⟩,by grind⟩
  intro pos
  by_cases gb : g=b
  · subst g
    exact Ledger.firstB s leg tp gp
  rw [add_other (Ne.symm gb)] at pos
  obtain ⟨q,r,uq,ur,qr,nq,nr,both⟩ := h.linked pos
  refine ⟨q,r,uq,ur,qr,fun t => nq t.1,fun t => nr t.1,?_⟩
  intro f zf nf
  obtain ⟨one,two⟩ := both f zf nf
  unfold without turn erase
  by_cases fi : f=i
  · have := two (.inr fi)
    grind
  grind

theorem Ledger.endDiag (h : Ledger e Z U T b i d) (s : Marks e Z U T a b i d)
    (_leg : e i g) (q) (uq : U q) :
    erase e i g q b ∨ erase e i g q q := by
  by_cases eq : q=i
  · subst q
    have := h.loop uq
    have := s.wholeI uq
    have := s.ib
    unfold erase
    grind
  exact (h.diag q uq).imp (fun y => ⟨y,by grind⟩) (fun y => ⟨y,by grind⟩)

theorem Ledger.road (book : Ledger e Z U T b i d) (active : 0<d b)
    (h) (zh : Z h) (nh : ¬U h) (g : Sq) :
    ∃ q, U q ∧ erase e i g h q := by
  obtain ⟨p,q,up,uq,pq,_,_,both⟩ := book.linked active
  obtain ⟨one,two⟩ := both h zh nh
  by_cases hi : h=i
  · have := two (.inr hi)
    by_cases pg : p=g
    · exact ⟨q,uq,this.2,by grind⟩
    exact ⟨p,up,this.1,by grind⟩
  rcases one with a|a
  · exact ⟨p,up,a,by grind⟩
  exact ⟨q,uq,a,by grind⟩

theorem Marks.sealed (s : Marks e Z U T a b i d) (done : size T=0)
    (uz : ∀ p, U p → Z p) (p) (up : U p) (_gb : g=b) (all : d p+d b=6)
    (bp : erase e i g b p) (pp : erase e i g p p) (q) (pq : erase e i g p q) :
    U q ∨ q=b := by
  have nt (q) : ¬ T q := fun h => (Nat.ne_of_gt (size_pos h)) done
  have zp := uz _ up
  obtain ⟨common,_⟩ := s.past _ zp (by have := s.left;omega)
  have pa := common p zp (nt _) (.inl bp.1) pp.1
  rcases s.pool.dst _ _ pq.1 with zq|qb
  · left
    apply Classical.byContradiction
    intro nq
    have qa := common q zq (nt _) (.inr nq) pq.1
    grind
  exact .inr qb

/-- The two uses of the danger graph in the nine-visit argument. -/
structure Ending (Z U : Sites) (b : Sq) (F : Grid) : Prop where
  notB : ∀ i, ¬F i b
  partner : ∀ p, U p → ∃ q, U q ∧ q≠p ∧ ¬F p q
  close : ∀ {e : Grid} {T : Sites} {a i g : Sq} {d : Profile}, Marks e Z U T a b i d →
    Ledger e Z U T b i d → e i g → size T=0 → final (erase e i g) g F

theorem Matching.ending (s : Matching Z U b F) : Ending Z U b F := by
  refine ⟨s.notB,?_,fun marks _ use done => (marks.finish use done s).close⟩
  intro p up
  obtain ⟨q,⟨uq,qp⟩,safe⟩ := choose_outside (S:=without U p) (T:=F p)
    (by have := s.degree p;have := Attack.drop up;have := s.three;omega)
  exact ⟨q,uq,qp,safe⟩

end Ring
end
end UT3.Kernel
