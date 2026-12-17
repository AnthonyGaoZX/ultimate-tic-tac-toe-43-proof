import UT3.Kernel.Marks

/-! Forcing X through the hub once saves an exterior visit. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Ring
open Rim

variable {a b c f g h i j k p q r t x y z : Sq} {m n : Nat} {Z U W S T R : Sites} {v d : Profile}
    {e w F : Grid} {P : Goal}


def Two (b : Sq) (T : Sites) (F : Grid) (v : Profile) : Prop :=
  ∃ x y, ¬ F x y ∧ ∀ p, p≠b → v p ≤ bit (T p) + bit (p=x) + bit (p=y)

theorem Two.stop (s : ∀ i, ¬F i b) : Two b T F nilV :=
  ⟨b,b,s b,fun _ _ => Nat.zero_le _⟩

theorem Two.spare (s : ∀ i, ¬F i b) (h : Spare T v) : Two b T F v := by
  obtain ⟨x,cap⟩ := h
  exact ⟨x,b,s _,fun p _ => Nat.le_trans (cap p) (Nat.le_add_right _ _)⟩

theorem Two.hub (s : Two b T F v) : Two b T F (add b v) := by
  obtain ⟨x,y,no,cap⟩ := s
  exact ⟨x,y,no,fun p ne => by rw [add_other ne];exact cap p ne⟩

theorem Two.step (s : Two b T F v) (ni : ¬T i) :
    Two b (expand T i) F (add i v) := by
  obtain ⟨x,y,no,cap⟩ := s
  refine ⟨x,y,no,?_⟩
  intro q qb
  have low := cap q qb
  by_cases qi : q=i
  · subst q
    rw [bit_false ni] at low
    rw [add_here,bit_true (show expand T i i from .inr rfl)]
    omega
  simpa [add,expand,qi] using low

theorem restore (tp : T p) : expand (without T p) p = T := by
  funext q
  apply propext
  unfold expand without
  grind

theorem longer {G : Option Sq} (play : Race m e G P) (time : m≤n) :
    Race n e G P := by
  induction n generalizing m e G P with
  | zero => have : m=0 := by omega
            subst m; exact play
  | succ n ih =>
    cases m with
    | zero => exact .inl play
    | succ m =>
      rcases play.open with stop|⟨i,j,ok,leg,rest⟩
      · exact .inl stop
      exact .inr ⟨i,j,ok,leg,fun h => rest.1 (by omega),
        fun q r act move => ih (rest.2 _ _ act move) (by omega)⟩

/-- After playing fb, the hub b has a surplus of one outgoing edge.
At the first unpaired b→h we can answer hf. -/
structure Surplus (e : Grid) (Z T : Sites) (b i f : Sq) : Prop where
  count : size Z = 7
  nb : ¬ Z b
  no : ¬ e b b
  dst : ∀ p q, e p q → Z q ∨ q=b
  sub : ∀ q, T q → Z q
  here : T f
  fresh : ∀ p q, T p → p≠f → Z q → e p q ∧ e q p
  link : ∀ p, T p → p≠f → (e p b ↔ e b p)
  balance : size (e b) = size (col e b)+1
  bf : e b f
  fb : ¬e f b
  out : ∀ q, Z q → e f q
  into : ∀ q, Z q → q≠i → e q f
  path : ∀ q, e b q → ¬ e q b → e q f

theorem Surplus.diff (s : Surplus e Z T b i f) (zp : Z p) : p≠b := fun eq => s.nb (eq ▸ zp)
theorem Surplus.atF (s : Surplus e Z T b i f) : Z f := s.sub _ s.here
theorem Surplus.destination (s : Surplus e Z T b i f) (use : e b h) : Z h :=
  (s.dst _ _ use).resolve_right (by have := s.no;grind)

theorem Marks.surplus (s : Marks e Z U T a b i d) (use : e i f) (tf : T f) (uf : U f) :
    Surplus (turn e i f b) Z T b i f := by
  have zf := s.pool.sub _ tf
  have fb := s.pool.diff zf
  have ib := s.ib
  have ni := s.marked
  have fi : f≠i := by grind
  have yes := s.whole _ tf uf
  have other := (s.pool.link f tf).mp yes
  refine ⟨s.pool.count,s.pool.nb,fun m => s.pool.no m.1.1,fun p q h => s.pool.dst _ _ h.1.1,
    s.pool.sub,tf,?_,?_,?_,by unfold turn erase;grind,fun t => t.2 ⟨rfl,rfl⟩,?_,?_,?_⟩
  · intro p q tp pf zq
    have := s.pool.fresh p q tp zq
    have := s.pool.diff (s.pool.sub _ tp)
    have := s.pool.diff zq
    unfold turn erase
    grind
  · intro p tp pf
    have := s.pool.link _ tp
    unfold turn erase
    grind
  · have pair : erase e i f f b := ⟨yes,by grind⟩
    have bal : size (e b)=size (col e b) := s.pool.balance
    have := lost use b
    have := lostCol use b
    have := lost pair b
    have := lostCol pair b
    unfold turn
    simp only [bit_false ib.symm,bit_false fb.symm,bit_true True.intro] at *
    omega
  · intro q zq
    have := s.pool.diff zq
    have := (s.pool.fresh f q tf zq).1
    unfold turn erase
    grind
  · intro q zq qi
    have := (s.pool.fresh f q tf zq).2
    unfold turn erase
    grind
  intro q bq qb
  have zq := s.fromB _ bq.1.1
  have ne : q≠i := by
    intro eq
    subst q
    have := s.wholeI zq
    unfold turn erase at qb
    grind
  have z : Z q := (s.pool.dst _ _ bq.1.1).resolve_right (by have := s.pool.no; grind)
  have := (s.pool.fresh f q tf z).2
  unfold turn erase
  grind

theorem Surplus.back (s : Surplus e Z T b i f) (use : e b h) (hb : e h b) :
    Surplus (turn e b h b) Z T b i f := by
  have ne := s.diff (s.destination use)
  have fb := s.diff s.atF
  have hf : h≠f := by have := s.fb;grind
  refine ⟨s.count,s.nb,fun m => s.no m.1.1,fun p q leg => s.dst _ _ leg.1.1,s.sub,s.here,
    ?_,?_,?_,⟨⟨s.bf,by grind⟩,by grind⟩,fun m => s.fb m.1.1,?_,?_,?_⟩
  · intro p q tp pf zq
    have := s.diff (s.sub _ tp)
    have := s.diff zq
    have := s.fresh p q tp pf zq
    unfold turn erase
    grind
  · intro p tp pf
    have := s.link p tp pf
    unfold turn erase
    grind
  · have second : erase e b h h b := ⟨hb,by grind⟩
    have := s.balance
    have := lost use b
    have := lostCol use b
    have := lost second b
    have := lostCol second b
    unfold turn
    simp only [bit_false ne.symm,bit_true True.intro] at *
    omega
  · intro q zq
    exact ⟨⟨s.out q zq,by grind⟩,by grind⟩
  · intro q zq qi
    have := s.diff zq
    exact ⟨⟨s.into q zq qi,by grind⟩,by grind⟩
  intro q bq qb
  have neQ := s.diff (s.destination bq.1.1)
  have qh : q≠h := fun eq => bq.1.2 ⟨rfl,eq⟩
  have lost : ¬e q b := fun yes => qb ⟨⟨yes,by grind⟩,by grind⟩
  exact ⟨⟨s.path _ bq.1.1 lost,by grind⟩,by grind⟩

theorem Surplus.release (s : Surplus e Z T b i f) (use : e b h) (no : ¬e h b) :
    Pool (turn e b h f) b Z (without T f) := by
  have zh := s.destination use
  have ne := s.diff zh
  have fb := s.diff s.atF
  have hf := s.path _ use no
  have nt (th : T h) : h=f :=
    Classical.byContradiction fun diff => no ((s.link h th diff).mpr use)
  refine ⟨s.count,s.nb,fun m => s.no m.1.1,fun p q leg => s.dst _ _ leg.1.1,
    fun p tp => s.sub p tp.1,?_,?_,?_⟩
  · intro p q tp zq
    have := s.diff (s.sub _ tp.1)
    have := s.diff zq
    have := s.fresh p q tp.1 tp.2 zq
    unfold without at tp
    unfold turn erase
    grind
  · intro p tp
    have := s.link p tp.1 tp.2
    unfold without at tp
    unfold turn erase
    grind
  · have second : erase e b h h f := ⟨hf,by grind⟩
    have := s.balance
    have := lost use b
    have := lostCol use b
    have := lost second b
    have := lostCol second b
    change size (erase (erase e b h) h f b) = size (col (erase (erase e b h) h f) b)
    simp only [bit_false ne.symm,bit_false fb.symm,bit_true True.intro] at *
    omega

theorem Surplus.play (s : Surplus e Z T b i f) (rel : ∀ i, ¬F i b)
    (time : n ≤ size T+2) : Secure n e (some b) (Two b T F) := by
  induction n generalizing e with
  | zero => exact fun _ X => ⟨nilV,X,Two.stop rel⟩
  | succ n ih =>
    intro B X
    rcases X.at with stop|⟨h,use,rest⟩
    · exact ⟨nilV,stop,Two.stop rel⟩
    have hb := s.diff (s.destination use)
    by_cases can : e h b
    · have next := s.back use can
      obtain ⟨v,hv,good⟩ := ih next (by omega) _ (rest.next ⟨can,by grind⟩ ⟨f,next.bf⟩)
      exact ⟨add b v,hv,good.hub⟩
    have fb := s.diff s.atF
    obtain ⟨q,⟨⟨zq,qf⟩,qi⟩,qh⟩ := pick (S:=fun t => ((Z t ∧ t≠f) ∧ t≠i) ∧ t≠h)
      (by
        have := s.count
        have := drop_le Z f
        have := drop_le (fun t => Z t ∧ t≠f) i
        have := drop_le (fun t => (Z t ∧ t≠f) ∧ t≠i) h
        omega)
    have qb := s.diff zq
    have fq : turn e b h f f q := ⟨⟨s.out _ zq,by grind⟩,by grind⟩
    have qf' : turn e b h f q f := ⟨⟨s.into _ zq qi,by grind⟩,by grind⟩
    have ready := s.release use can
    have play := rest.next (r:=f) ⟨s.path _ use can,by grind⟩ ⟨q,fq⟩
    have left := Attack.drop s.here
    obtain ⟨v,hv,cap⟩ := ready.eight s.atF (fun t => t.2 rfl)
      ⟨q,f,qf,qf'⟩ (n:=n) (by omega) _ play
    rw [restore s.here] at cap
    exact ⟨add b v,hv,(Two.spare rel cap).hub⟩

end Ring
end
end UT3.Kernel
