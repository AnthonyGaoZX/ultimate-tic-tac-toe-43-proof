import UT3.Kernel.Fans

/-! Transfer the protected sets to actual boards, when the two special exits have already been spent. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Late
open Prefix Shift Guard Attack

variable {a b c d f i j k p q r : Sq} {m n : Nat} {T I W R P M U S D : Sites} {v : Profile}
    {e w : Grid} {g : Option Sq} {B : Goal} {u : Board} {path : List Sq}

structure Duel (u : Board) (b d : Sq) (U R : Sites) : Prop where
  op : Opposite b d
  left : ∀ i, U i → ordinary b d i
  right : ∀ i, R i → ordinary b d i
  slots : grid u = fans d b (ordinary b d) U R
  act : u.active = aim (grid u) d
  basic : ∀ i, i≠d → 1 ≤ charge u i
  two : ∀ i, i=b ∨ U i ∧ R i → 2 ≤ charge u i

theorem Duel.refute (h : Duel u b d U R) (safe : noLine (plus S d))
    (sub : ∀ i, R i → ¬U i → S i)
    (need : UT3.Kernel.Budget u n v) (held : Cap d b S R v) : False := by
  obtain ⟨l,hl,price⟩ := need
  apply safe l hl
  intro i hi
  have lo := (price i hi).1
  by_cases id : i=d
  · exact .inr id
  left
  apply Classical.byContradiction
  intro si
  obtain ⟨one,none⟩ := held.2 i id si
  have := h.basic i id
  have ri : plus R b i := Classical.byContradiction (fun no => by have := none no;omega)
  have two := h.two i (ri.elim (fun r => .inr ⟨Classical.byContradiction (fun z => si (sub i r z)),r⟩) Or.inl)
  omega

theorem Duel.live (h : Duel u b d U R) : ¬ u.won true = true := by
  intro w
  obtain ⟨l,hl,price⟩ := won_budget w 0
  apply noLine.pair d b l hl
  intro i hi
  by_cases id : i=d
  · exact .inl id
  have := (price i hi).1
  have := h.basic i id
  unfold nilV at *
  omega

theorem Duel.out (h : Duel u b d U R) (rk : R k) :
    (d,k) ∈ u.moves ∧ (u.play false (d,k)).active = some k := by
  have dk : grid u d k := by rw [h.slots]; exact .inr (.inl ⟨rfl,rk⟩)
  have leg := (move_iff u d k).mpr ⟨.inr (h.act.trans (aim_open dk)),dk⟩
  have open1 : grid (u.play false (d,k)) k k := by
    rw [grid_play leg,h.slots]
    exact ⟨.inl ⟨h.right _ rk,h.right _ rk⟩,fun z => (h.right _ rk).2 z.1⟩
  exact ⟨leg,(next_active _ _ _ _).trans (aim_open open1)⟩

theorem Duel.delay (h : Duel u b d U R) (many : 2 ≤ size U) (larger : 4 < size R)
    (g : Layout d b (ordinary b d) S) (safe : noLine (plus S d))
    (sub : ∀ i, R i → ¬U i → S i)
    (time : n+2 ≤ size U + size R) :
    ¬ Force (2*n+1) false u := by
  intro early
  have reply := no_force_first early h.live
  rw [h.act,h.slots] at reply
  obtain ⟨v,hv,cap⟩ := g.standard h.left h.right larger many time _ reply
  exact h.refute safe sub hv cap

theorem Duel.fixed (h : Duel u b d U R) (many : 2 ≤ size U) (larger : 4 < size R)
    (g : Layout d b (ordinary b d) S) (safe : noLine (plus S d))
    (sub : ∀ i, R i → ¬U i → S i)
    (time : n+2 ≤ size U + size R) (rk : R k) (sk : S k) :
    ¬ Force (2*n) true (u.play false (d,k)) := by
  intro early
  obtain ⟨leg,act⟩ := h.out rk
  have play := extract early
  rw [act,grid_play leg,h.slots] at play
  obtain ⟨v,hv,cap⟩ := g.forced h.left h.right larger many time rk sk _ play
  exact h.refute safe sub (budget_back leg hv) cap

theorem Duel.forbid (h : Duel u b d (ordinary b d) (ordinary b d))
    (wk : ordinary b d k) (best : Best (u.play false (d,k)) 20 (i,j)) :
    i=k ∧ (j=b ∨ j=d) := by
  obtain ⟨leg,act⟩ := h.out wk
  obtain ⟨allow,slot⟩ := (move_iff _ _ _).mp best.1
  rw [act,allows_some] at allow
  subst i
  refine ⟨rfl,?_⟩
  apply Classical.byContradiction
  intro no
  rw [grid_play leg,h.slots] at slot
  have kb := wk.1.2
  have kd := wk.2
  have wj : ordinary b d j := by
    have f := slot.1
    unfold fans at f
    grind
  obtain ⟨S,g,safe,sk⟩ := one4 h.op wk
  have reply := chosen (n:=10) best.1 best.2
  rw [grid_play leg,h.slots] at reply
  obtain ⟨v,hv,c⟩ := g.deflect sk wj _ reply
  exact h.refute safe (fun _ r t => (t r).elim) (budget_back leg hv) (c.safe sk g)

theorem cost_pair (o : (f,k)∈u.moves) (x : (i,j)∈(u.play false (f,k)).moves) (p : Sq) :
    charge u p ≤ charge (pairPlay u f k i j) p + (if p=i then 1 else 0) := by
  have a := cost_step o false p
  have b := cost_step x true p
  simp at a b
  unfold pairPlay
  omega

def beforeSecond (b d t : Sq) (U : Sites) :=
  edge (edge (fans d b (ordinary b d) U (ordinary b d)) d d) b t

structure Once (u : Board) (b d t : Sq) (U : Sites) : Prop where
  op : Opposite b d
  special : pair 4 d t
  sub : ∀ i, U i → ordinary b d i
  slots : grid u = beforeSecond b d t U
  act : u.active = aim (grid u) b
  basic : ∀ i, 1 ≤ charge u i
  two : ∀ i, i=b ∨ U i → 2 ≤ charge u i
  ban : 32 ≤ charge u 4

theorem Reserve.special (h : Reserve u b U) (op : Opposite b d) (ud : U d)
    (fi : pair 4 d i) (ft : pair 4 d a) (ai : a≠i) :
    (b,i)∈u.moves ∧ (d,b)∈(u.play false (b,i)).moves ∧
    Once (pairPlay u b i d b) b d a (without U d) := by
  have bd := op.1.2.2
  have fd := op.1.2.1
  have fb := op.1.1
  have u4 : ¬U 4 := fun x => (h.sub _ x).1 rfl
  have ub : ¬U b := fun x => (h.sub _ x).2 rfl
  have bi : b≠i := by unfold pair at fi;grind
  have bi' : (b,i)∈u.moves ∧ allows (u.play false (b,i)).active d := by
    rcases fi with eq|eq
    · subst i
      obtain ⟨leg,_,act,_⟩ := h.free
      exact ⟨leg,.inl act⟩
    subst i
    obtain ⟨leg,act,_⟩ := h.out ud
    exact ⟨leg,.inr act⟩
  obtain ⟨leg,allow⟩ := bi'
  have x : (d,b) ∈ (u.play false (b,i)).moves := by
    apply (move_iff _ _ _).mpr
    refine ⟨allow,?_⟩
    rw [grid_play leg,h.slots]
    exact ⟨.inl (.inr (.inr ⟨rfl,ud⟩)),by grind⟩
  refine ⟨leg,x,op,ft,fun k hk => ⟨h.sub _ hk.1,hk.2⟩,?_,next_active _ _ _ _,?_,?_,?_⟩
  · rw [pairPlay,grid_play x,grid_play leg,h.slots]
    apply grid_eq
    have sub := h.sub
    unfold others at sub
    unfold pair at fi ft
    unfold beforeSecond fans erase circle wheel edge ordinary outer others without
    grind
  · intro k
    have y := cost_pair leg x k
    by_cases kd : k=d
    · subst k; have := h.two d (.inr ud);simp at y;omega
    rw [ite_eq_right kd,Nat.add_zero] at y
    exact Nat.le_trans (h.basic k) y
  · intro k hk
    have y := cost_pair leg x k
    have kd : k≠d := by unfold without at hk;grind
    rw [ite_eq_right kd,Nat.add_zero] at y
    exact Nat.le_trans (h.two _ (hk.imp_right And.left)) y
  have y := cost_pair leg x 4
  rw [ite_eq_right fd,Nat.add_zero] at y
  exact Nat.le_trans h.ban y

theorem Once.second (h : Once u b d a U) :
    (b,a)∈u.moves ∧ (d,d)∈(u.play false (b,a)).moves ∧
      Duel (pairPlay u b a d d) b d U (ordinary b d) := by
  have bd := h.op.1.2.2
  have fd := h.op.1.2.1
  have fb := h.op.1.1
  have ba : grid u b a := by
    rw [h.slots]
    exact .inr ⟨rfl,rfl⟩
  have leg := (move_iff _ _ _).mpr ⟨.inr (h.act.trans (aim_open ba)),ba⟩
  have dd : grid (u.play false (b,a)) d d := by
    rw [grid_play leg,h.slots]
    exact ⟨.inl (.inr ⟨rfl,rfl⟩),by grind⟩
  have sub := h.sub
  have step := h.special
  have x : (d,d)∈(u.play false (b,a)).moves := by
    apply (move_iff _ _ _).mpr
    refine ⟨?_,dd⟩
    rw [next_active]
    rcases step with eq|eq
    · subst a
      left
      apply aim_empty
      rw [grid_play leg,h.slots]
      unfold ordinary outer others at sub
      have u4 : ¬U 4 := by grind
      unfold emptyRow erase beforeSecond fans edge ordinary outer others
      grind
    subst a
    exact .inr (aim_open dd)
  refine ⟨leg,x,h.op,sub,fun _ hi => hi,?_,next_active _ _ _ _,?_,?_⟩
  · rw [pairPlay,grid_play x,grid_play leg,h.slots]
    apply grid_eq
    unfold ordinary outer others at sub
    unfold pair at step
    have na : ¬U a := by grind
    unfold beforeSecond edge fans erase ordinary outer others
    grind
  · intro k kd
    have y := cost_pair leg x k
    rw [ite_eq_right kd,Nat.add_zero] at y
    exact Nat.le_trans (h.basic k) y
  intro k hk
  have kd : k≠d := hk.elim (fun eq => by grind) (fun t => t.2.2)
  have y := cost_pair leg x k
  rw [ite_eq_right kd,Nat.add_zero] at y
  exact Nat.le_trans (h.two _ (hk.imp_right And.left)) y

theorem Duel.repeat (h : Duel u b d U R) (rk : R k) (uk : U k) :
    (k,d)∈(u.play false (d,k)).moves ∧ Duel (pairPlay u d k k d) b d U (without R k) := by
  obtain ⟨leg,act⟩ := h.out rk
  have kd := (h.right _ rk).2
  have kb := (h.right _ rk).1.2
  have bd := h.op.1.2.2
  have x : (k,d)∈(u.play false (d,k)).moves := by
    apply (move_iff _ _ _).mpr
    refine ⟨.inr act,?_⟩
    rw [grid_play leg,h.slots]
    exact ⟨.inr (.inr (.inl ⟨rfl,rk⟩)),by grind⟩
  refine ⟨x,h.op,h.left,fun i hi => h.right _ hi.1,?_,next_active _ _ _ _,?_,?_⟩
  · rw [pairPlay,grid_play x,grid_play leg,h.slots]
    apply grid_eq
    unfold fans erase without ordinary outer others
    grind
  · intro i id
    have z := cost_pair leg x i
    by_cases ik : i=k
    · subst i
      have := h.two _ (.inr ⟨uk,rk⟩)
      simp at z
      omega
    rw [ite_eq_right ik,Nat.add_zero] at z
    exact Nat.le_trans (h.basic _ id) z
  intro i hi
  have z := cost_pair leg x i
  have ik : i≠k := by unfold without at hi;grind
  rw [ite_eq_right ik,Nat.add_zero] at z
  exact Nat.le_trans (h.two i (hi.imp_right fun r => ⟨r.1,r.2.1⟩)) z

def stage21 (path : List Sq) (b d i j : Sq) : Board :=
  pairPlay (pairPlay (at17 path b) b i d b) b j d d

theorem afterSpecials (nd : path.Nodup) (nc : 4∉path) (len : path.length=7)
    (op : Opposite b d) (fresh : b∉path)
    (fi : pair 4 d i) (sj : pair 4 d j) (ji : j≠i) :
    Duel (stage21 path b d i j) b d (ordinary b d) (ordinary b d) ∧
    view (stage21 path b d i j) = ply21 path b d i j := by
  have b4 := Ne.symm op.1.1
  have r := initial nd nc len b4 fresh
  have wd : others 4 b d := ⟨Ne.symm op.1.2.1,Ne.symm op.1.2.2⟩
  obtain ⟨o,x,a⟩ := r.special op wd fi sj ji
  obtain ⟨o',x',g⟩ := a.second
  refine ⟨g,?_⟩
  obtain ⟨fr,z⟩ := path_standard nd nc
  obtain ⟨one,_,_,xx⟩ := playO fr b4 (show ¬used path b from fresh)
  rw [stage21,pairPlay,view_play x',view_play o',pairPlay,view_play x,view_play o,
    at17,pairPlay,view_play (xx b),view_play one]
  rfl

theorem exactStep {m : Move} (h : ExactLeft (n+1) true u) (good : Best u n m) :
    ExactLeft n false (u.play true m) := by
  refine ⟨good.2,?_⟩
  intro l hl w
  apply h.2 (l+1) (by omega)
  have high := h.1
  rw [Force] at high ⊢
  rcases high with done|⟨al,nonempty,_⟩
  · exact .inl done
  refine .inr ⟨al,nonempty,?_⟩
  simp only [↓reduceIte]
  exact ⟨_,good.1,w⟩

theorem postponed (op : Opposite b d) (wk : ordinary b d k)
    (h : Duel u b d (ordinary b d) (ordinary b d)) :
    ¬Force 20 true (u.play false (d,k)) := by
  obtain ⟨S,g,safe,sk⟩ := one4 op wk
  have := op.ordinary6
  exact h.fixed (n:=10) (by omega) (by omega) g safe (by grind) (by omega) wk sk

theorem switchback (h : Duel u b d (ordinary b d) (ordinary b d))
    (wk : ordinary b d k) (wp : ordinary b d p) (pk : p≠k) :
    (d,p)∈(pairPlay u d k k d).moves ∧ ¬Force 18 true ((pairPlay u d k k d).play false (d,p)) := by
  have r := (h.repeat wk wk).2
  have rp : without (ordinary b d) k p := ⟨wp,pk⟩
  obtain ⟨S,g,safe,sp⟩ := one4 h.op wp
  have six := h.op.ordinary6
  have count : size (without (ordinary b d) k)+1=6 := (drop_eq wk).trans six
  exact ⟨(r.out rp).1,
    r.fixed (n:=9) (by omega) (by omega) g safe (fun i hi no => (no hi.1).elim) (by omega) rp sp⟩

theorem pass {m : Move} (h : Force (n+1) false u)
    (safe : ¬u.won true = true) (leg : m∈u.moves) :
    Force n true (u.play false m) := by
  rcases m with ⟨i,j⟩
  obtain ⟨a,b⟩ := (move_iff _ _ _).mp leg
  exact force_send h safe a b

theorem bothExact (nd : path.Nodup) (nc : 4∉path) (len : path.length=7)
    (op : Opposite b d) (fresh : b∉path)
    (fi : pair 4 d i) (sj : pair 4 d j) (ji : j≠i) (wk : ordinary b d k) :
    let w := stage21 path b d i j
    let x := w.play false (d,k)
    ExactLeft 22 false w ∧ (d,k)∈w.moves ∧ ExactLeft 21 true x ∧
      (∀ m, Best x 20 m ↔ m=(k,b) ∨ m=(k,d)) ∧
      ∀ r, r=b ∨ r=d → ExactLeft 20 false (x.play true (k,r)) := by
  obtain ⟨h,at21⟩ := afterSpecials nd nc len op fresh fi sj ji
  let w := stage21 path b d i j
  have leg := (h.out wk).1
  have high : Force 22 false w := by
    rw [plain_equiv,at21]
    exact post (n:=11) op (ready21 nd nc len op fresh fi sj ji)
      (.inl ⟨rfl,fun _ a => a⟩) arrived (by rw [op.ordinary6])
  have later := postponed op wk h
  have exactX : ExactLeft 21 true (w.play false (d,k)) :=
    ⟨pass high h.live leg,fun m lt early => later (early.weaken (by omega))⟩
  have exactO : ExactLeft 22 false w := by
    refine ⟨high,?_⟩
    intro l lt win
    exact later (pass (win.weaken (by omega)) h.live leg)
  have can (r : Sq) (hr : r=b ∨ r=d) : Best (w.play false (d,k)) 20 (k,r) := by
    obtain ⟨law,win⟩ := (Attack.choice23 nd nc len op fresh fi sj ji wk).2 r hr
    have eq : view (w.play false (d,k)) = putO (ply21 path b d i j) d k := by
      rw [view_play leg,at21]
      rfl
    have ok : (k,r)∈(w.play false (d,k)).moves := toBoard (by rw [eq];exact law)
    refine ⟨ok,?_⟩
    rw [plain_equiv,view_play ok,eq]
    exact win
  refine ⟨exactO,leg,exactX,?_,fun r hr => exactStep exactX (can _ hr)⟩
  rintro ⟨p,q⟩
  constructor
  · intro best
    obtain ⟨eq,g⟩ := h.forbid wk best
    grind
  rintro (eq|eq)
  · cases eq; exact can b (.inl rfl)
  cases eq; exact can d (.inr rfl)

theorem back24 (nd : path.Nodup) (nc : 4∉path) (len : path.length=7)
    (op : Opposite b d) (fresh : b∉path)
    (fi : pair 4 d i) (sj : pair 4 d j) (ji : j≠i) (wk : ordinary b d k)
    (wp : ordinary b d p) (pk : p≠k) :
    let w := pairPlay (stage21 path b d i j) d k k d
    (d,p)∈w.moves ∧ ExactLeft 19 true (w.play false (d,p)) := by
  have h := (afterSpecials nd nc len op fresh fi sj ji).1
  obtain ⟨leg,low⟩ := switchback h wk wp pk
  have high := (bothExact nd nc len op fresh fi sj ji wk).2.2.2.2 d (.inr rfl)
  exact ⟨leg,pass high.1 (h.repeat wk wk).2.live leg,
    fun m lt win => low (win.weaken (by omega))⟩

#print axioms bothExact
#print axioms back24

end Late
end
end UT3.Kernel
