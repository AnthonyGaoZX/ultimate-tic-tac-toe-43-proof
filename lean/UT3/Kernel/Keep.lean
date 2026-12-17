import UT3.Kernel.Blocks

/-! An O policy for a pair of hubs, including the case of one missing pair inside the ordinary fields. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Guard

variable {a b c d f g h i j k p q r t x y z : Sq} {m n l : Nat} {Z U W S T R V L : Sites}
    {v : Profile} {e w : Grid} {B : Goal}

def Cap (h b : Sq) (S T : Sites) (v : Profile) :=
  (v h=0 ∨ v b=0) ∧ ∀ i, i≠h → ¬S i → v i ≤ 1 ∧ (¬plus T b i → v i=0)

theorem Cap.stop : Cap h b S T nilV := by simp [Cap,nilV]

theorem Cap.safe (ok : Cap h b S T v) (sk : S k) (g : Layout h b W S) : Cap h b S T (add k v) := by
  have wk := g.sub _ sk
  have := g.nh
  have := g.nb
  refine ⟨by rw [add_other (show h≠k by grind),add_other (show b≠k by grind)];exact ok.1,?_⟩
  intro i ih si
  rw [add_other (show i≠k by grind)]
  exact ok.2 i ih si

theorem Cap.atHub (ok : Alone h v) (bh : b≠h) : Cap h b S T v := by
  refine ⟨.inr (ok b bh),?_⟩
  intro i ih _
  simp [ok i ih]

structure Zone (e : Grid) (h b : Sq) (W S T : Sites) : Prop extends Web e h b W S where
  subT : ∀ i, T i → W i
  narrow : ∀ i, e h i → T i
  spare : ∃ i, e h i ∧ ¬S i

structure Budget (e : Grid) (b : Sq) (W S T : Sites) (m : Nat) : Prop
    extends Wide e b W S m where
  enough : ∀ i, plus W b i → m+1 ≤ supply e T i

theorem Zone.lockOn (g : Zone e h b W S R) (subT : ∀ i, T i → W i)
    (room : ∀ i, T i → 2 ≤ supply e (plus W b) i)
    (enough : ∀ i, plus W b i → m+1 ≤ supply e T i)
    (sk : S k) (hk : e h k) (time : n+1 ≤ size (e h)+m) :
    Defend n (erase (erase e h k) k k) (aim (erase (erase e h k) k k) k)
      (StrictTrim h T) := by
  have kh := g.toLayout.away (i:=k) (.inl (g.sub _ sk))
  have back : erase (erase e h k) k k k h := ⟨⟨(g.sym _ _).mp hk,by grind⟩,by grind⟩
  let F := erase (erase (erase e h k) k k) k h
  have flip : ∀ q, F h q ↔ F q h := by
    intro q;have := g.sym h q
    unfold F erase;grind
  have hh : ¬ F h h := fun z => g.nh (g.top h z.1.1.1)
  obtain ⟨r,hr,nr⟩ := g.spare
  have keep : F h r := by unfold F erase;grind
  have pos := size_pos keep
  have num : size (F h)+1 = size (e h) := by
    have eq : F h = without (e h) k := by funext q;unfold F erase without;grind
    rw [eq];exact drop_eq hk
  let U := without T k
  let R := strip F h
  have nt : ¬T h := fun z => g.nh (subT _ z)
  have many (i : Sq) (vi : plus W b i) : m ≤ supply R U i := by
    have bound := enough i vi
    have loss := supply_cut e i k T
    have ih := g.toLayout.away vi
    have pick : supply e (without T k) i ≤ supply R U i := by
      apply size_mono
      unfold R strip U F erase without
      grind
    omega
  have lim : n-size (F h) ≤ m := by omega
  have amp : Ample (n-size (F h)) R U (fun _ => False) := by
    constructor
    · exact Nat.le_trans lim (Nat.le_trans (many b (.inr rfl)) (supply_le R U b))
    · intro p hp
      have wp := subT p hp.1
      have ph := g.toLayout.away (i:=p) (.inl wp)
      have pk := hp.2
      have bound := room p hp.1
      have loss := supply_cut e p p (plus W b)
      obtain ⟨j,slot,vj,jp⟩ := pick (S:=fun j => e p j ∧ without (plus W b) p j)
        (by unfold supply at bound loss;omega)
      have jh := g.toLayout.away vj
      have loop := g.loops p wp
      exact ⟨by unfold R strip F erase;grind,j,jp,by unfold R strip F erase;grind⟩
    · intro i
      by_cases vi : plus W b i
      · exact .inl (Nat.le_trans lim (many _ vi))
      right
      intro j slot
      exact (slot.2.1 ((g.only i j slot.1.1.1.1).resolve_left vi)).elim
  have ready (q : Sq) (hq : F h q) :
      Ample (n-size (F h)) (edge (strip F h) q h) U (fun _ => False) :=
    amp.edge (Nat.le_trans lim (many _ (.inl (g.top _ hq.1.1.1))))
  intro B reply
  have next := reply.next back ⟨r,keep⟩
  obtain ⟨v,hv,cap⟩ := intercept hh flip pos (T:=U) (fun x => nt x.1) ready _ next
  exact ⟨v,hv,cap.mono (fun _ v => v.1)⟩

theorem Zone.doubled (g : Zone e h b W S T)
    (room : ∀ i, T i → 2 ≤ supply e (plus W b) i)
    (enough : ∀ i, plus W b i → m+1 ≤ supply e T i)
    (sk : S k) (hk : e h k) (time : n+1 ≤ size (e h)+m) :
    Defend n (erase (erase e h k) k k) (aim (erase (erase e h k) k k) k)
      (Cap h b S T) := by
  intro B reply
  obtain ⟨v,hv,cap⟩ := g.lockOn g.subT room enough sk hk time B reply
  have no : ¬T b := fun z => g.nb (g.subT _ z)
  refine ⟨v,hv,.inr ((cap b g.bh).2 no),?_⟩
  intro i ih _
  exact ⟨(cap i ih).1,fun no => (cap i ih).2 (fun x => no (.inl x))⟩

theorem Zone.move (g : Zone e h b W S T) (sk : S k) (a : Sq) (ak : a≠k) :
    Zone (both e k a) h b W S T := by
  refine ⟨g.toWeb.pair ak.symm,g.subT,fun i y => g.narrow i y.1.1,?_⟩
  obtain ⟨i,y,ns⟩ := g.spare
  have kh := g.toLayout.away (i:=k) (.inl (g.sub _ sk))
  exact ⟨i,⟨⟨y,by grind⟩,by grind⟩,ns⟩

theorem Zone.pay (g : Zone e h b W S T) (w : Budget e b W S T m) (p : Sq) :
    Budget (both e h p) b W S T m := by
  refine ⟨w.toWide.keep g.toLayout p,?_⟩
  intro i vi
  have nt : ¬T h := fun t => g.nh (g.subT _ t)
  have ih := g.toLayout.away vi
  apply Nat.le_trans (w.enough i vi)
  apply size_mono
  unfold both erase
  grind

theorem oneLost (e : Grid) (T : Sites) (i : Sq) (kj : k≠j) :
    supply e T i ≤ supply (both e k j) T i + 1 := by
  by_cases ik : i=k
  · apply Nat.le_trans (supply_cut e i j T)
    apply Nat.add_le_add_right
    apply size_mono
    unfold without both erase
    grind
  apply Nat.le_trans (supply_cut e i k T)
  apply Nat.add_le_add_right
  apply size_mono
  unfold without both erase
  grind

theorem Budget.lose (w : Budget e b W S T (m+1)) (kj : k≠j) :
    Budget (both e k j) b W S T m := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i hi
    have := w.rich _ hi
    have := oneLost e (plus W b) i kj
    omega
  · obtain ⟨p,hp,high⟩ := w.choice
    have := oneLost e W p kj
    exact ⟨p,hp,by omega⟩
  intro i hi
  have := w.enough _ hi
  have := oneLost e T i kj
  omega

def Limit (e : Grid) (h b : Sq) (W S T : Sites) (n : Nat) :=
  size (e h) ≤ n → Budget e b W S T (n-size (e h))

theorem Zone.pick (g : Zone e h b W S T) (time : Limit e h b W S T n)
    (push : ∀ k, e h k → S k → Secure n (erase e h k) (some k) (Cap h b S T)) :
    Defend n e (aim e h) (Cap h b S T) := by
  intro B play
  by_cases ok : ∃ k, e h k ∧ S k
  · obtain ⟨k,y,sk⟩ := ok
    have kh := g.toLayout.away (i:=k) (.inl (g.sub _ sk))
    exact push k y sk _ (play.next y ⟨k,g.loops k (g.sub _ sk),by grind⟩)
  have all : ∀ i, e h i → ¬S i := fun i hi si => ok ⟨i,hi,si⟩
  by_cases left : size (e h) ≤ n
  · obtain ⟨v,hv,c⟩ := g.toWeb.finish (n:=n) all (time left).toWide (by omega) _ play
    have noS : ¬S h := fun z => g.nh (g.sub _ z)
    have noH : ¬targets e h b S h := by
      rintro ((s|eq)|edge)
      · exact noS s
      · exact g.bh eq.symm
      exact g.nh (g.top _ edge)
    refine ⟨v,hv,.inl ((c h noS).2 noH),?_⟩
    intro i _ ni
    obtain ⟨one,no⟩ := c _ ni
    refine ⟨one,fun z => no ?_⟩
    rintro ((w|eq)|edge)
    · exact ni w
    · exact z (.inr eq)
    exact z (.inl (g.narrow _ edge))
  have count := g.toWeb.last all
  cases n with
  | zero => exact ⟨nilV,play.1 rfl,.stop⟩
  | succ n =>
    have none : n=0 := by omega
    subst n
    obtain ⟨i,ri,_⟩ := g.spare
    have wi := g.top _ ri
    have ih := g.toLayout.away (i:=i) (.inl wi)
    have next := play.next ri ⟨i,g.loops _ wi,by grind⟩
    rcases next.at with stop|⟨j,_,tail⟩
    · exact ⟨nilV,stop,.stop⟩
    refine ⟨_,tail.1 rfl,.inl (by rw [add_other (Ne.symm ih)];rfl),?_⟩
    intro p _ _
    have ti := g.narrow _ ri
    by_cases pi : p=i
    · subst p;simp [nilV,plus,ti]
    simp [nilV,add_other pi]

theorem Zone.hold (g : Zone e h b W S T) (time : Limit e h b W S T n)
    (hk : e h k) (sk : S k) :
    Secure n (erase e h k) (some k) (Cap h b S T) := by
  induction n generalizing e k with
  | zero => exact fun _ play => ⟨nilV,play,.stop⟩
  | succ n ih =>
    intro B play
    rcases play.at with stop|⟨j,x,reply⟩
    · exact ⟨nilV,stop,.stop⟩
    have kh := g.toLayout.away (i:=k) (.inl (g.sub _ sk))
    have count := g.toWeb.drop hk
    by_cases jh : j=h
    · subst j
      have new : Zone (both e h k) h b W S T := by
        refine ⟨g.toWeb.pair (Ne.symm kh),g.subT,fun i y => g.narrow i y.1.1,?_⟩
        obtain ⟨i,y,ns⟩ := g.spare
        exact ⟨i,⟨⟨y,by grind⟩,by grind⟩,ns⟩
      have limit : Limit (both e h k) h b W S T n := by
        intro le
        rw [show n-size (both e h k h) = n+1-size (e h) by omega]
        exact g.pay (time (by omega)) k
      obtain ⟨v,hv,c⟩ := new.pick limit (fun _ r s => ih new limit r s) _ reply
      exact ⟨_,hv,c.safe sk g.toLayout⟩
    by_cases jk : j=k
    · subst j
      by_cases left : size (e h) ≤ n+1
      · obtain ⟨v,hv,c⟩ := g.doubled (n:=n)
          (fun i hi => Nat.le_trans (Nat.le_add_left 2 _) ((time left).rich i (.inl (g.subT i hi))))
          (time left).enough sk hk (by omega) _ reply
        exact ⟨_,hv,c.safe sk g.toLayout⟩
      have back : erase (erase e h k) k k k h := ⟨⟨(g.sym _ _).mp hk,by grind⟩,by grind⟩
      let F := erase (erase (erase e h k) k k) k h
      have flip : ∀ q, F h q ↔ F q h := by
        intro q;have := g.sym h q
        unfold F erase;grind
      have hh : ¬ F h h := fun z => g.nh (g.top h z.1.1.1)
      have same : F h = both e h k h := by funext i;unfold F both erase;grind
      obtain ⟨v,hv,c⟩ := locked (n:=n) hh flip (by rw [same];omega) _ (reply.here back)
      exact ⟨_,hv,(Cap.atHub c g.bh).safe sk g.toLayout⟩
    have back : erase (erase e h k) k j j k :=
      ⟨⟨(g.sym _ _).mp x.1,by grind⟩,by grind⟩
    let F := both e k j
    have next := g.move sk j jk
    have same : F h = e h := by funext i; unfold F both erase;grind
    have limit : Limit F h b W S T n := by
      intro le
      rw [same] at le ⊢
      have z := time (by omega)
      rw [show n+1-size (e h) = n-size (e h)+1 by omega] at z
      exact z.lose (Ne.symm jk)
    have eq : erase (erase (erase e h k) k j) j k = erase F h k := by
      apply grid_eq
      unfold F both erase
      grind
    have after := reply.here back
    have live : erase F h k k k := ⟨next.loops _ (g.sub _ sk),by grind⟩
    rw [eq,aim_open live] at after
    obtain ⟨v,hv,c⟩ := ih next limit (by change F h k;rw [same];exact hk) sk _ after
    exact ⟨_,hv,c.safe sk g.toLayout⟩

theorem Zone.guard (g : Zone e h b W S T) (w : Budget e b W S T m)
    (time : n ≤ size (e h)+m) :
    Defend n e (aim e h) (Cap h b S T) := by
  have pay : Limit e h b W S T n := by
    intro _
    obtain ⟨p,hp,f⟩ := w.choice
    refine ⟨⟨?_,⟨p,hp,by omega⟩⟩,?_⟩
    · intro i hi;have := w.rich i hi;omega
    intro i hi;have := w.enough i hi;omega
  exact g.pick pay (fun _ y s => g.hold pay y s)

#print axioms Zone.guard

end Guard
end
end UT3.Kernel
