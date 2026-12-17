import UT3.Kernel.Ledger

/-! If X exhausts the hub before any other visits, the seven-field clique is still intact. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Ring
open Rim

variable {a b c f g h i j k p q r t x y z : Sq} {m n : Nat} {Z U W S T R : Sites} {v d : Profile}
    {e w F : Grid} {P : Goal}


/-- Whenever some non-spoke remains and a spoke is active, all visits so
far have gone via b. -/
def Early (e : Grid) (Z U T : Sites) (i : Sq) :=
  U i → (∃ p, T p ∧ ¬ U p) →
    (∀ q, Z q → ¬ T q → U q) ∧ (∀ p q, Z p → Z q → e p q)

theorem Early.next (s : Early e Z U T i) (leg : e i b)
    (h : Marks e Z U T a b i d) :
    Early (turn e i b p) Z U (without T p) p := by
  rintro up ⟨q,tq,nq⟩
  obtain ⟨old,avail⟩ := s (h.intoB _ leg) ⟨q,tq.1,nq⟩
  constructor
  · intro r zr nt
    by_cases rp : r=p
    · exact rp.symm ▸ up
    exact old _ zr fun t => nt ⟨t,rp⟩
  intro x y zx zy
  have := h.pool.diff zx
  have := h.pool.diff zy
  exact ⟨⟨avail _ _ zx zy,by grind⟩,by grind⟩

theorem Early.empty (h : Marks e Z U T a b i d) (s : Early e Z U T i)
    (leg : e i b) (pos : 0 < size T) (old : ∀ q, T q → ¬ U q) :
    T = (fun p => Z p ∧ ¬U p) ∧
    ∃ p, e b p ∧ turn e i b p = clique Z := by
  obtain ⟨r,tr⟩ := pick pos
  obtain ⟨past,avail⟩ := s (h.intoB _ leg) ⟨r,tr,old _ tr⟩
  have sub := h.pool.sub
  have Tdef : T = (fun p => Z p ∧ ¬U p) := by
    funext q
    apply propext
    exact ⟨fun t => ⟨sub _ t,old _ t⟩,fun x =>
      Classical.byContradiction fun miss => x.2 (past _ x.1 miss)⟩
  have only (q) (qb : e q b) : q=i := by
    have uq := h.intoB _ qb
    have zq : Z q := (h.src _ _ qb).resolve_right (by have := h.pool.no;grind)
    have nt : ¬T q := fun t => old q t uq
    have n : size (e q) ≥ 8 := by
      have bd := insert_eq h.pool.nb
      rw [h.pool.count] at bd
      change 7 + 1 ≤ size (e q)
      rw [←bd]
      exact size_mono fun p x => x.elim (avail q p zq) fun pb => pb.symm ▸ qb
    apply Classical.byContradiction
    intro qi
    have c := h.paid q zq
    rw [bit_true uq,bit_true (show ¬T q ∧ q≠i from ⟨nt,qi⟩)] at c
    omega
  have small : size (e b) ≤ 1 := by
    rw [h.pool.balance,small_iff]
    exact fun p q hp hq => (only _ hp).trans (only _ hq).symm
  obtain ⟨p,bp,_⟩ := h.pool.excess leg
  refine ⟨Tdef,p,bp,?_⟩
  apply grid_eq
  intro q r
  constructor
  · intro t
    have s1 := h.src q r t.1.1
    have s2 := h.pool.dst q r t.1.1
    have both : q≠b := by
      intro eq
      subst q
      exact t.2 ⟨rfl,small_iff.mp small _ _ t.1.1 bp⟩
    have no : r≠b := by
      intro eq
      subst r
      exact t.1.2 ⟨only _ t.1.1,rfl⟩
    exact ⟨s1.resolve_right both,s2.resolve_right no⟩
  intro t
  have := h.pool.diff t.1
  have := h.pool.diff t.2
  exact ⟨⟨avail _ _ t.1 t.2,by grind⟩,by grind⟩

theorem Matching.compl (s : Matching Z U b F) : size (fun p => Z p ∧ ¬U p) = 4 := by
  have eq : size (fun p => Z p ∧ U p) = size U :=
    size_eq fun p => ⟨fun h => h.2,fun u => ⟨s.sub p u,u⟩⟩
  have := partition Z U
  rw [eq,s.three,s.seven] at this
  omega

theorem Ending.last {G : Grid} (proof : Ending Z U b F) (s : Matching Z U b G) (up : U p) :
    Secure 6 (clique Z) (some p) (Two b (fun r => Z r ∧ ¬U r) F) := by
  let V := fun r => Z r ∧ ¬U r
  obtain ⟨q,uq,qp,safe⟩ := proof.partner _ up
  have nq : ¬V q := fun t => t.2 uq
  have no : ¬ expand V q p := by unfold expand V;grind
  have sub (r) (hr : expand V q r) : Z r :=
    hr.elim (fun h => h.1) fun eq => eq.symm ▸ s.sub _ uq
  have count : size (expand V q) = 5 := by
    have k : size V = 4 := s.compl
    exact (insert_eq nq).trans (by omega)
  have spread : Ample 5 (clique Z) (expand V q) (fun _ => False) := by
    refine ⟨Nat.le_of_eq count.symm,?_,?_⟩
    · intro r hr
      have zr := sub _ hr
      exact ⟨⟨zr,zr⟩,p,by grind,zr,s.sub _ up⟩
    intro r
    by_cases zr : Z r
    · left
      rw [← count]
      exact size_mono fun t ht => ⟨⟨zr,sub _ ht⟩,ht⟩
    exact .inr fun j t => (zr t.1).elim
  intro B X
  obtain ⟨v,hv,cap⟩ := spread.go no _ X
  refine ⟨v,hv,p,q,safe,?_⟩
  intro r _
  obtain ⟨lim,out⟩ := cap r (by simp)
  by_cases rp : r=p
  · rw [bit_true rp]; omega
  by_cases rq : r=q
  · rw [bit_true rq]; omega
  by_cases vr : V r
  · change v r ≤ bit (V r) + _ + _
    rw [bit_true vr]; omega
  rw [out rp (by unfold expand;grind)]
  omega

theorem Marks.jump (s : Marks e Z U T a b i d) (_use : e i g) (tp : T p)
    (gp : e g p) (R : Replies n (erase e i g) (aim (erase e i g) g) P) :
    Race n (turn e i g p) (some p) P := by
  obtain ⟨q,zq,ne⟩ := pick (S:=without Z p)
    (by have := Attack.drop (s.pool.sub _ tp);have := s.pool.count;omega)
  have pi : p≠i := by have := s.marked;grind
  have room : turn e i g p p q := ⟨⟨(s.pool.fresh _ _ tp zq).1,by grind⟩,by grind⟩
  exact R.next ⟨gp,by grind⟩ ⟨q,room⟩

theorem Marks.busy {G : Grid} (s : Marks e Z U T a b i d) (rel : Matching Z U b G)
    (book : Ledger e Z U T b i d) (ending : Ending Z U b F)
    (early : Early e Z U T i) (time : n = size T+3) :
    Secure n e (some i) (Two b (expand T i) F) := by
  induction n generalizing e T i d with
  | zero => omega
  | succ n ih =>
    intro B X
    rcases X.at with stop|⟨g,use,rest⟩
    · exact ⟨nilV,stop,Two.stop ending.notB⟩
    suffices ∃ v, shift B i v ∧ Two b T F v by
      obtain ⟨v,hv,ok⟩ := this
      exact ⟨add i v,hv,ok.step s.marked⟩
    by_cases done : size T=0
    · have eq : n=2 := by omega
      subst n
      obtain ⟨v,hv,p,q,good,cap⟩ := ending.close s book use done _ rest
      exact ⟨v,hv,p,q,good,fun r _ => by have := cap r;omega⟩
    have pos : 0<size T := by omega
    have next (p) (tp : T p) (new : T g → g=p) (gp : e g p)
        (fresh : U p → g≠p) (ready : Early (turn e i g p) Z U (without T p) p) :
        ∃ v, shift B i v ∧ Two b T F v := by
      have now := Attack.drop tp
      obtain ⟨v,hv,ok⟩ := ih (s.next use tp new gp) (book.next s use tp gp fresh) ready (by omega) _ (s.jump use tp gp rest)
      rw [restore tp] at ok
      exact ⟨v,hv,ok⟩
    rcases s.pool.dst _ _ use with zg|gb
    · by_cases tg : T g
      · by_cases ug : U g
        · have surplus := s.surplus use tg ug
          have gi : g≠i := by have := s.marked;grind
          have pair : erase e i g g b := ⟨s.whole _ tg ug,by grind⟩
          exact surplus.play ending.notB (n:=n) (by omega) _ (rest.next pair ⟨g,surplus.bf⟩)
        exact next g tg (fun _ => rfl) (s.pool.fresh g g tg zg).1 (fun u => (ug u).elim) fun u => (ug u).elim
      by_cases left : ∃ p, T p ∧ ¬U p
      · obtain ⟨p,tp,nu⟩ := left
        exact next p tp (fun t => (tg t).elim) (s.pool.fresh p g tp zg).2 (by grind) fun u => (nu u).elim
      obtain ⟨p,tp⟩ := pick pos
      exact next p tp (fun t => (tg t).elim) (s.pool.fresh p g tp zg).2 (by grind)
        fun _ ⟨q,hq,nu⟩ => (left ⟨q,hq.1,nu⟩).elim
    subst g
    by_cases fresh : ∃ p, T p ∧ U p
    · obtain ⟨p,tp,up⟩ := fresh
      exact next p tp (fun t => (s.pool.nb (s.pool.sub _ t)).elim)
        ((s.pool.link p tp).mp (s.whole _ tp up)) (fun _ => (s.pool.diff (s.pool.sub _ tp)).symm) (early.next use s)
    obtain ⟨eq,p,bp,cl⟩ := early.empty s use pos (fun q tq uq => fresh ⟨q,tq,uq⟩)
    have up := s.fromB _ bp
    have zp := rel.sub _ up
    have play : Race n (turn e i b p) (some p) (shift B i) := by
      have room : turn e i b p p p := by rw [cl];exact ⟨zp,zp⟩
      have ne := s.ib
      exact rest.next ⟨bp,by grind⟩ ⟨p,room⟩
    have num : n=6 := by rw [eq,rel.compl] at time;omega
    rw [cl,num] at play
    rw [eq]
    exact ending.last rel up _ play

end Ring
end
end UT3.Kernel
