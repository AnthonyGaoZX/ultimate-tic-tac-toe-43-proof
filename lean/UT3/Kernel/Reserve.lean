import UT3.Kernel.Prefix

/-! Spreading on seven fields with an auxiliary hub. At most one repeat in the first eight visits. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Rim

variable {a b c d f i j k p q : Sq} {m n : Nat} {U Z T P C : Sites} {v : Profile}
    {e w : Grid} {g : Option Sq} {B : Goal}


structure Pool (e : Grid) (b : Sq) (Z T : Sites) : Prop where
  count : size Z=7
  nb : ¬ Z b
  no : ¬e b b
  dst : ∀ i j, e i j → Z j ∨ j=b
  sub : ∀ i, T i → Z i
  fresh : ∀ i j, T i → Z j → e i j ∧ e j i
  link : ∀ i, T i → (e i b ↔ e b i)
  balance : size (e b) = size (fun i => e i b)

def Off (e : Grid) (b : Sq) (T : Sites) := ∀ p, T p → ¬ e p b
def Closed (e : Grid) (b : Sq) (T : Sites) (i : Sq) := ¬ e i b ∧ Off e b T
def Later (i : Sq) (T : Sites) : Sites := expand T i

def Single (T : Sites) (v : Profile) := ∀ i, v i ≤ bit (T i)
def Spare (T : Sites) (v : Profile) := ∃ p, ∀ i, v i ≤ bit (T i) + bit (i=p)

theorem Pool.diff (h : Pool e b Z T) (zi : Z i) : i≠b :=
  fun eq => h.nb (eq ▸ zi)

theorem Pool.next (h : Pool e b Z T) (zi : Z i) (zp : Z p)
    (ni : ¬T i) (target : T j → j=p) (ij : e i j) (jp : e j p) :
    Pool (turn e i j p) b Z (without T p) := by
  have ib := h.diff zi
  have pb := h.diff zp
  refine ⟨h.count,h.nb,fun v => h.no v.1.1,fun i j v => h.dst i j v.1.1,
    fun i hi => h.sub i hi.1,?_,?_,?_⟩
  · intro s t hs zt
    obtain ⟨out,into⟩ := h.fresh s t hs.1 zt
    unfold turn erase
    unfold without at hs
    grind
  · intro s hs
    have x := h.link s hs.1
    unfold without at hs
    unfold turn erase
    grind
  by_cases jb : j=b
  · subst j
    have left : (turn e i b p) b = without (e b) p := by
      funext q
      apply propext
      unfold turn erase without
      grind
    have right : (fun q => turn e i b p q b) = without (fun q => e q b) i := by
      funext q
      apply propext
      unfold turn erase without
      grind
    rw [left,right]
    have := h.balance
    have lo := Attack.drop (A:=e b) jp
    have hi := Attack.drop (A:=fun q => e q b) (k:=i) ij
    omega
  have left : (turn e i j p) b = e b := by
    funext q
    apply propext
    unfold turn erase
    grind
  have right : (fun q => turn e i j p q b) = (fun q => e q b) := by
    funext q
    apply propext
    unfold turn erase
    grind
  rw [left,right]
  exact h.balance

theorem Pool.excess (h : Pool e b Z T) (m : e i b) :
    ∃ p, e b p ∧ (p=i ∨ ¬e p b) := by
  have low := Attack.drop (A:=fun q => e q b) (k:=i) m
  rw [←h.balance] at low
  obtain ⟨p,hp,missing⟩ := choose_outside
    (S:=e b) (T:=without (fun q => e q b) i) (by omega)
  exact ⟨p,hp,by unfold without at missing; grind⟩

theorem Pool.atZ (h : Pool e b Z T) (zi : Z i) (ni : ¬ T i)
    (ij : e i j) (zj : Z j) (pos : 0 < size T)
    (R : Replies n (erase e i j) (aim (erase e i j) j) B) :
    ∃ p, T p ∧ Pool (turn e i j p) b Z (without T p) ∧
      Race n (turn e i j p) (some p) B := by
  obtain ⟨p,tp,choice⟩ : ∃ p, T p ∧ (T j → j=p) := by
    by_cases tj : T j
    · exact ⟨j,tj,fun _ => rfl⟩
    obtain ⟨p,tp⟩ := pick pos
    exact ⟨p,tp,fun y => (tj y).elim⟩
  have zp := h.sub _ tp
  have jp := (h.fresh p j tp zj).2
  have pi : p≠i := by grind
  have back : erase e i j j p := ⟨jp,by grind⟩
  obtain ⟨q,zq,ne⟩ := pick (S:=without Z p) (by
    have := Attack.drop zp
    rw [h.count] at this
    omega)
  have room : turn e i j p p q := ⟨⟨(h.fresh _ _ tp zq).1,by grind⟩,by grind⟩
  exact ⟨p,tp,h.next zi zp ni choice ij jp,R.next back ⟨q,room⟩⟩

theorem Pool.freeRow (h : Pool e b Z T) (tp : T p) (i j : Sq) :
    ∃ q r, q ≠ p ∧ turn e i j p q r := by
  have three : size (fun q => (Z q ∧ q≠p) ∧ q≠i) > 1 := by
    have := h.count
    have := drop_le Z p
    have := drop_le (fun q => Z q ∧ q≠p) i
    omega
  have left := drop_le (fun q => (Z q ∧ q≠p) ∧ q≠i) j
  obtain ⟨q,⟨⟨zq,qp⟩,qi⟩,qj⟩ := pick (S:=fun q => ((Z q ∧ q≠p) ∧ q≠i) ∧ q≠j) (by omega)
  exact ⟨q,p,qp,⟨(h.fresh _ _ tp zq).2,by grind⟩,by grind⟩

theorem Pool.atB (h : Pool e b Z T) (zi : Z i) (ni : ¬T i)
    (ib : e i b) (pos : 0 < size T)
    (R : Replies n (erase e i b) (aim (erase e i b) b) B) :
    (∃ p, T p ∧ Pool (turn e i b p) b Z (without T p) ∧
      Race n (turn e i b p) (some p) B) ∨
    ∃ p, Z p ∧ ¬T p ∧ Pool (turn e i b p) b Z T ∧ Closed (turn e i b p) b T p ∧
      Race n (turn e i b p) (some p) B := by
  have ne := h.diff zi
  have noT : ¬ T b := fun hb => h.nb (h.sub _ hb)
  by_cases some : ∃ p, T p ∧ e b p
  · obtain ⟨p,tp,bp⟩ := some
    have zp := h.sub _ tp
    have room : turn e i b p p p :=
      ⟨⟨(h.fresh _ _ tp zp).1,fun z => h.diff zp z.2⟩,fun z => h.diff zp z.1⟩
    exact .inl ⟨p,tp,h.next zi zp ni (by grind) ib bp,R.next ⟨bp,by grind⟩ ⟨p,room⟩⟩
  right
  obtain ⟨p,bp,old⟩ := h.excess ib
  have zp : Z p := (h.dst _ _ bp).resolve_right (by have := h.no; grind)
  have pb := h.diff zp
  have nt : ¬T p := fun y => some ⟨p,y,bp⟩
  have rest := h.next zi zp ni (by grind) ib bp
  have eq : without T p = T := by funext q; apply propext; unfold without; grind
  rw [eq] at rest
  obtain ⟨q,tq⟩ := pick pos
  have qb := h.diff (h.sub _ tq)
  have room : turn e i b p p q :=
    ⟨⟨(h.fresh q p tq zp).2,by grind⟩,by grind⟩
  refine ⟨p,zp,nt,rest,⟨?_,?_⟩,R.next ⟨bp,by grind⟩ ⟨q,room⟩⟩
  · unfold turn erase; grind
  exact fun r tr bad => some ⟨r,tr,(h.link r tr).mp bad.1.1⟩

theorem Race.any {s t : Sq} (m : e s t) (play : Replies n e (aim e j) B) :
    ∃ w g, Race n w g B := by
  by_cases empty : emptyRow e j
  · exact ⟨_,_,play.2 s t (.inl (aim_empty empty)) m⟩
  obtain ⟨p,jp⟩ : ∃ p, e j p := Classical.byContradiction fun bad =>
    empty (fun i hi => bad ⟨i,hi⟩)
  exact ⟨_,_,play.here jp⟩

theorem Closed.next (cl : Closed e b T i) (tp : T p) :
    Closed (turn e i j p) b (without T p) p :=
  ⟨fun z => cl.2 p tp z.1.1,fun q h z => cl.2 q h.1 z.1.1⟩

theorem Pool.single (h : Pool e b Z T) (zi : Z i) (ni : ¬T i) (cl : Closed e b T i)
    (time : n ≤ size T+1) :
    Secure n e (some i) (Single (expand T i)) := by
  induction n generalizing e T i with
  | zero => exact fun _ play => ⟨nilV,play,fun _ => Nat.zero_le _⟩
  | succ n ih =>
    intro P play
    rcases play.at with stop|⟨j,ij,R⟩
    · exact ⟨nilV,stop,fun _ => Nat.zero_le _⟩
    by_cases end' : n=0
    · refine ⟨add i nilV,R.1 end',?_⟩
      intro q
      by_cases qi : q=i
      · simp [qi,expand,nilV]
      rw [add_other qi]
      exact Nat.zero_le _
    have zj := (h.dst _ _ ij).resolve_right (fun eq => cl.1 (eq ▸ ij))
    obtain ⟨p,tp,fresh,X⟩ := h.atZ zi ni ij zj (by omega) R
    have t := Attack.drop tp
    obtain ⟨v,hv,s⟩ := ih fresh (h.sub _ tp) (fun z => z.2 rfl) (cl.next tp) (by omega) _ X
    have eq : expand (without T p) p = T := by
      funext q
      apply propext
      unfold expand without
      grind
    rw [eq] at s
    refine ⟨add i v,hv,?_⟩
    intro q
    have bound := s q
    by_cases qi : q=i
    · subst q
      rw [bit_false ni] at bound
      simp [expand,show v i=0 by omega]
    simpa [add,expand,qi] using bound

theorem Spare.step (h : Spare T v) (hi : ¬T i) :
    Spare (expand T i) (add i v) := by
  obtain ⟨p,x⟩ := h
  refine ⟨p,?_⟩
  intro q
  have := x q
  by_cases qi : q=i
  · subst q
    rw [bit_false hi] at this
    rw [add_here,bit_true (show expand T i i from .inr rfl)]
    omega
  simpa [add,expand,qi] using this

theorem Spare.fromLast {t : Sq} (x : ∀ p, v p ≤ 1 ∧ (p≠t → v p=0)) :
    Spare T v := by
  refine ⟨t,?_⟩
  intro p
  by_cases pt : p=t
  · rw [bit_true pt]; have := (x p).1; omega
  rw [(x p).2 pt]
  exact Nat.zero_le _

theorem Pool.eight (h : Pool e b Z T) (zi : Z i) (ni : ¬T i)
    (left : ∃ q r, q ≠ i ∧ e q r) (time : n ≤ size T+2) :
    Secure n e (some i) (Spare (expand T i)) := by
  induction n generalizing e T i with
  | zero => exact fun _ play => ⟨nilV,play,i,fun _ => Nat.zero_le _⟩
  | succ n ih =>
    intro P play
    rcases play.at with stop|⟨j,ij,R⟩
    · exact ⟨nilV,stop,i,fun _ => Nat.zero_le _⟩
    by_cases finish : n≤1
    · obtain ⟨q,r,ne,m⟩ := left
      obtain ⟨w,g,next⟩ := Race.any (s:=q) (t:=r) ⟨m,fun h => ne h.1⟩ R
      obtain ⟨v,hv,x,s⟩ := short finish _ next
      exact ⟨add i v,hv,(Spare.fromLast s).step ni⟩
    have pos : 0 < size T := by omega
    have again (p : Sq) (tp : T p) (ok : Pool (turn e i j p) b Z (without T p))
        (X : Race n (turn e i j p) (some p) (shift P i)) :
        ∃ v, P v ∧ Spare (expand T i) v := by
      have more := Attack.drop tp
      obtain ⟨v,hv,good⟩ := ih ok (h.sub _ tp) (fun z => z.2 rfl)
        (h.freeRow tp _ _) (by omega) _ X
      have eq : expand (without T p) p = T := by
        funext q
        apply propext
        unfold expand without
        grind
      rw [eq] at good
      exact ⟨add i v,hv,good.step ni⟩
    rcases h.dst _ _ ij with zj|jb
    · obtain ⟨p,tp,ok,X⟩ := h.atZ zi ni ij zj pos R
      exact again p tp ok X
    subst j
    rcases h.atB zi ni ij pos R with ⟨p,tp,ok,X⟩|⟨p,zp,notT,ok,cl,X⟩
    · exact again p tp ok X
    obtain ⟨v,hv,one⟩ := ok.single zp notT cl (by omega : n≤size T+1) _ X
    have spare : Spare T v := by
      refine ⟨p,?_⟩
      intro q
      have bound := one q
      by_cases qp : q=p
      · subst q; simp [expand,notT] at bound ⊢; exact bound
      simpa [expand,qp] using bound
    exact ⟨add i v,hv,spare.step ni⟩

end Rim
end
end UT3.Kernel
