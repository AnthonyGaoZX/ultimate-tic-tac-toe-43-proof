import UT3.Kernel.Nineteen

/-! Use a particular exit last among the four ordinary offers. By then the marks played by O in h have cut every small-board line. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Three
open Guard Late

variable {a b c d f g h i j k p q r t x y z : Sq} {m n l : Nat} {Z U W S T R V L : Sites}
    {v : Profile} {e w : Grid} {B : Goal} {u : Board} {z' : Tile} {o : Option Sq} {turn : Bool}


structure Sequence4 (h b : Sq) (W S : Sites) (p : Sq) : Prop extends Layout h b W S where
  sp : S p
  early : noLine (plus (without S p) h)
  later : noLine S

def Wall (u : Board) (h : Sq) (S : Sites) :=
  Band u h S ∨ ∀ l∈lines, ∃ i, touches l i ∧ (S i ∨ digit (u.atF h) i=2)

structure Shutter (h b : Sq) (W S : Sites) (p : Sq) : Prop extends Sequence4 h b W S p where
  cut : noLine (fun i => ¬S i)

structure Monitor (u : Board) (h b : Sq) (W T S : Sites) (p : Sq) : Prop
    extends Sequence4 h b W S p where
  nbT : ¬T b
  one : ∀ i, ¬without S p i → 1 ≤ charge u i
  two : ∀ i, ¬S i → plus T b i → 2 ≤ charge u i ∨ i=b ∧ noLine (plus S b)
  ink : ∀ i, S i → ¬grid u h i → digit (u.atF h) i=2
  wall : Wall u h S

theorem Monitor.ns (g : Monitor u h b W T S p) : ¬S h := fun a => g.nh (g.sub _ a)

theorem Monitor.live (g : Monitor u h b W T S p) : ¬u.won true=true := by
  intro win
  obtain ⟨l,hl,pay⟩ := won_budget win 0
  apply g.later l hl
  intro i hi
  apply Classical.byContradiction
  intro ns
  have lo := g.one _ (fun r => ns r.1)
  have high := (pay _ hi).1
  unfold nilV at high;omega

theorem Monitor.step (g : Monitor u h b W T S p) (leg : (i,j)∈u.moves)
    (active : turn=true → without S p i) :
    Monitor (u.play turn (i,j)) h b W T S p := by
  have stay (r : Sq) (nr : ¬without S p r) : charge u r ≤ charge (u.play turn (i,j)) r := by
    have bad : ¬(r=i ∧ turn=true) := fun a => nr (a.1.symm ▸ active a.2)
    have := cost_step leg turn r
    rwa [ite_eq_right bad,Nat.add_zero] at this
  refine ⟨g.toSequence4,g.nbT,fun r nr => Nat.le_trans (g.one r nr) (stay r nr),
    fun r nr vr => (g.two r nr vr).imp_left (fun n => Nat.le_trans n (stay r (fun z => nr z.1))),?_,?_⟩
  case refine_2 =>
    have no : turn=true → h≠i := fun t eq => g.ns (eq.symm ▸ (active t).1)
    rcases g.wall with w|w
    · exact .inl (w.step (g.one _ (fun v => g.ns v.1)) leg no)
    right
    intro l hl
    obtain ⟨q,hq,e⟩ := w l hl
    refine ⟨q,hq,?_⟩
    rw [cells_after leg]
    cases turn <;> simp only [color] <;> grind
  intro r sr no
  rw [grid_play leg] at no
  rw [cells_after leg]
  have := g.ink _ sr
  have := g.ns
  unfold erase at no
  unfold without at active
  cases turn <;> simp only [color] <;> grind

theorem Monitor.dead (g : Monitor u h b W T S p) (off : ∀ i, S i → ¬grid u h i) :
    32 ≤ charge u h := by
  have lo := g.one h (fun t => g.ns t.1)
  have old : owner (u.atF h)≠1 := by
    intro y;unfold charge at lo;rw [owner_zero y] at lo;omega
  rcases g.wall with w|w
  · have z := w.earned (fun i e si => off i si e)
    unfold charge
    rw [show cost (u.atF h) = smallCost (u.atF h) from infoCost.property _]
    simp [smallCost,z]
  apply min_price old _ (by decide)
  intro l hl
  obtain ⟨i,hi,a⟩ := w l hl
  have ink := a.elim (fun si => g.ink _ si (off _ si)) id
  have val : spotCost (u.atF h) i=32 := by simp [spotCost,ink]
  rcases hi with rfl|rfl|rfl <;> unfold triple <;> omega

theorem Monitor.after (g : Monitor u h b W T S p) (ban : 32 ≤ charge u h)
    (m : Kernel.Budget u n v) (tiny : n<32) (c : Cap h b S T v) : False := by
  obtain ⟨l,hl,pay⟩ := m
  have all (i : Sq) (hi : touches l i) (ns : ¬S i) : i=b ∧ noLine (plus S b) := by
    obtain ⟨low,high⟩ := pay _ hi
    by_cases ih : i=h
    · subst i;omega
    have one := g.one i (fun x => ns x.1)
    obtain ⟨once,zero⟩ := c.2 _ ih ns
    have vi : plus T b i := Classical.byContradiction (fun t => by have := zero t;omega)
    exact (g.two i ns vi).resolve_left (by omega)
  by_cases yes : ∀ i, touches l i → S i
  · exact g.later l hl yes
  apply yes
  intro i hi
  apply Classical.byContradiction
  intro ns
  apply (all _ hi ns).2 l hl
  intro j hj
  by_cases sj : S j
  · exact .inl sj
  exact .inr (all j hj sj).1

theorem Monitor.before (g : Monitor u h b W T S p) (m : Kernel.Budget u n v)
    (cap : StrictTrim h (without T p) v) : False := by
  obtain ⟨l,hl,pay⟩ := m
  apply g.early l hl
  intro i hi
  by_cases ih : i=h
  · exact .inr ih
  left
  apply Classical.byContradiction
  intro ns
  have lo := (pay _ hi).1
  have one := g.one i ns
  obtain ⟨once,zero⟩ := cap _ ih
  have vi : without T p i := Classical.byContradiction (fun t => by have := zero t;omega)
  have two := (g.two i (fun t => ns ⟨t,vi.2⟩) (.inl vi.1)).resolve_right
    (fun t => g.nbT (t.1 ▸ vi.1))
  omega


def GuardTurn (u : Board) (h b : Sq) (W T S : Sites) (p : Sq) (n : Nat) (e : Grid) (k : Sq) :=
  Monitor u h b W T S p ∧ grid u=erase e h k ∧ u.active=some k ∧ Force (2*n) true u

theorem Monitor.offer (g : Monitor u h b W T S p)
    (slots : grid u=e) (act : u.active=aim e h) (high : Force (2*n+1) false u)
    (openK : e h k) (sk : S k) (loop : e k k) :
    GuardTurn (u.play false (h,k)) h b W T S p n e k := by
  have y : grid u h k := by rw [slots];exact openK
  have permit : allows u.active h := .inr (act.trans (aim_open openK))
  have o := (move_iff _ _ _).mpr ⟨permit,y⟩
  have kh := g.toLayout.away (i:=k) (.inl (g.sub _ sk))
  have new : grid (u.play false (h,k)) = erase e h k := by rw [grid_play o,slots]
  have ok : grid (u.play false (h,k)) k k := by rw [new];exact ⟨loop,by grind⟩
  exact ⟨g.step o (by simp),new,(next_active _ _ _ _).trans (aim_open ok),
    force_send high g.live permit y⟩

theorem Monitor.sendLast (g : Monitor u h b W T S p)
    (slots : grid u=e) (act : u.active=aim e h) (high : Force (2*n+1) false u)
    (hp : e h p) (loop : e p p) (last : ∀ i, without S p i → ¬e h i) :
    GuardTurn (u.play false (h,p)) h b W T S p n e p ∧
      32 ≤ charge (u.play false (h,p)) h := by
  have t := g.offer slots act high hp g.sp loop
  refine ⟨t,t.1.dead ?_⟩
  intro i si
  rw [t.2.1]
  unfold erase
  unfold without at last
  grind

theorem Limit.more (cost : Limit e h b W S (without T p) n) : Limit e h b W S T n := by
  intro le
  have y := cost le
  refine ⟨y.toWide,?_⟩
  intro i hi
  exact Nat.le_trans (y.enough i hi) (size_mono (fun j x => ⟨x.1,x.2.1⟩))

theorem Monitor.pick (g : Monitor u h b W T S p)
    (zone : Zone e h b W S T) (hp : e h p) (tiny : n<32)
    (cost : Limit e h b W S (without T p) n)
    (slots : grid u=e) (act : u.active=aim e h) (high : Force (2*n+1) false u)
    (push : ∀ k, e h k → without S p k →
      GuardTurn (u.play false (h,k)) h b W T S p n e k → False) : False := by
  by_cases openK : ∃ k, e h k ∧ without S p k
  · obtain ⟨k,hk,sk⟩ := openK
    exact push k hk sk (g.offer slots act high hk sk.1 (zone.loops k (g.sub _ sk.1)))
  obtain ⟨⟨f,net,now,win⟩,ban⟩ := g.sendLast slots act high hp
    (zone.loops _ (g.sub _ g.sp)) (by grind)
  have play := extract win
  rw [now,net] at play
  obtain ⟨v,hv,cap⟩ := zone.hold (Limit.more cost) hp g.sp _ play
  exact f.after ban hv tiny cap

theorem GuardTurn.doubled (run : GuardTurn u h b W T S p (n+1) e k)
    (z : Zone e h b W S T) (hk : e h k) (sk : without S p k)
    (time : n+1 ≤ size (e h)+m)
    (room : ∀ i, without T p i → 2 ≤ supply e (plus W b) i)
    (many : ∀ i, plus W b i → m+1 ≤ supply e (without T p) i)
    (leg : (k,k)∈u.moves) (win : Force (2*n+1) false (u.play true (k,k))) : False := by
  have t := run.1.step (turn:=true) leg (fun _ => sk)
  have o := no_force_first win t.live
  rw [next_active,grid_play leg,run.2.1] at o
  obtain ⟨v,hv,cap⟩ := z.lockOn (T:=without T p) (fun _ v => z.subT _ v.1) room many sk.1 hk time _ o
  exact t.before hv cap



theorem GuardTurn.take (run : GuardTurn u h b W T S p (n+1) e k) (sk : without S p k) :
    ∃ j, (k,j)∈u.moves ∧ erase e h k k j ∧ Monitor (u.play true (k,j)) h b W T S p ∧
       Force (2*n+1) false (u.play true (k,j)) := by
  obtain ⟨g,slots,act,win⟩ := run
  rw [Nat.mul_succ] at win
  obtain ⟨i,j,ok,slot,w⟩ := force_take win g.live
  rw [act,allows_some] at ok
  subst i
  have leg := (move_iff _ _ _).mpr ⟨.inr act,slot⟩
  rw [slots] at slot
  exact ⟨j,leg,slot,g.step leg (fun _ => sk),w⟩

theorem GuardTurn.back (run : GuardTurn u h b W T S p (n+1) e k)
    (zone : Zone e h b W S T) (sk : without S p k)
    (leg : (k,j)∈u.moves) (x : erase e h k k j) (win : Force (2*n+1) false (u.play true (k,j)))
    (jk : j≠k) (jh : j≠h) :
    GuardTurn ((u.play true (k,j)).play false (j,k)) h b W T S p n (both e k j) k := by
  have g := run.1
  have t := g.step (turn:=true) leg (fun _ => sk)
  have wk := g.sub _ sk.1
  have kh := g.toLayout.away (i:=k) (.inl wk)
  have revive : grid (u.play true (k,j)) j k := by
    rw [grid_play leg,run.2.1]
    exact ⟨⟨(zone.sym _ _).mp x.1,by grind⟩,by grind⟩
  have act : allows (u.play true (k,j)).active j := .inr ((next_active _ _ _ _).trans (aim_open revive))
  have back := (move_iff _ _ _).mpr ⟨act,revive⟩
  have eq : grid ((u.play true (k,j)).play false (j,k)) = erase (both e k j) h k := by
    rw [grid_play back,grid_play leg,run.2.1]
    apply grid_eq;unfold both erase;grind
  have loop : grid ((u.play true (k,j)).play false (j,k)) k k := by
    rw [eq]
    exact ⟨(zone.move sk.1 j jk).loops _ wk,by grind⟩
  exact ⟨t.step back (by simp),eq,(next_active _ _ _ _).trans (aim_open loop),
    force_send win t.live act revive⟩

theorem GuardTurn.block (run : GuardTurn u h b W T S p n e k) (z : Zone e h b W S T)
    (hk : e h k) (sk : without S p k) (hp : e h p) (tiny : n<32)
    (time : Limit e h b W S (without T p) n) : False := by
  induction n generalizing u e k with
  | zero => exact run.1.live run.2.2.2
  | succ n ih =>
    obtain ⟨j,leg,x,t,win⟩ := run.take sk
    have kh := z.toLayout.away (i:=k) (.inl (z.sub _ sk.1))
    have count := z.toWeb.drop hk
    by_cases jh : j=h
    · subst j
      have new : Zone (both e h k) h b W S T := by
        refine ⟨z.toWeb.pair (Ne.symm kh),z.subT,fun i y => z.narrow i y.1.1,?_⟩
        obtain ⟨i,y,ns⟩ := z.spare
        have ski := sk.1
        exact ⟨i,⟨⟨y,by grind⟩,by grind⟩,ns⟩
      have keep : both e h k h p := ⟨⟨hp,fun y => sk.2 y.2.symm⟩,by grind⟩
      have limit : Limit (both e h k) h b W S (without T p) n := by
        intro le
        rw [show n-size (both e h k h) = n+1-size (e h) by omega]
        have a := time (by omega)
        refine ⟨a.toWide.keep z.toLayout k,?_⟩
        intro i vi
        have nt : ¬without T p h := fun r => z.nh (z.subT _ r.1)
        have ha := z.toLayout.away vi
        apply Nat.le_trans (a.enough i vi)
        apply size_mono
        unfold both erase;grind
      have eq : grid (u.play true (k,h))=both e h k := by rw [grid_play leg,run.2.1];rfl
      apply t.pick new keep (by omega) limit eq ((next_active _ _ _ _).trans (by rw [eq])) win
      exact fun _ ok hk s => ih s new ok hk keep (by omega) limit
    by_cases jk : j=k
    · subst j
      by_cases left : size (e h) ≤ n+1
      · exact run.doubled z hk sk (by omega : n+1≤size (e h)+(n+1-size (e h)))
          (fun i hi => Nat.le_trans (Nat.le_add_left 2 _) ((time left).rich _ (.inl (z.subT _ hi.1))))
          (time left).enough leg win
      have back : erase (erase e h k) k k k h := ⟨⟨(z.sym _ _).mp hk,by grind⟩,by grind⟩
      let F := erase (erase (erase e h k) k k) k h
      have flip : ∀ q, F h q ↔ F q h := by
        intro q;have := z.sym h q
        unfold F erase;grind
      have hh : ¬ F h h := fun y => z.nh (z.top h y.1.1.1)
      have same : F h = both e h k h := by funext i;unfold F both erase;grind
      have reply := no_force_first win t.live
      rw [next_active,grid_play leg,run.2.1] at reply
      obtain ⟨v,hv,c⟩ := locked (n:=n) hh flip (by rw [same];omega) _ (reply.here back)
      exact t.before hv (fun i r => by simp [c i r])
    have same : both e k j h = e h := by funext i;unfold both erase;grind
    have limit : Limit (both e k j) h b W S (without T p) n := by
      intro le
      rw [same] at le ⊢
      have a := time (by omega)
      rw [show n+1-size (e h) = n-size (e h)+1 by omega] at a
      exact a.lose (Ne.symm jk)
    exact ih (run.back z sk leg x win jk jh) (z.move sk.1 j jk) (by rw [same];exact hk)
      sk (by rw [same];exact hp) (by omega) limit

#print axioms GuardTurn.block


end Three
end
end UT3.Kernel
