import UT3.Kernel.Passage

/-! Four rounds in a symmetric graph. The size of the unused subset at b is immaterial. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Three
open Guard Late

variable {a b c d f g h i j k p q r t x y z : Sq} {m n l : Nat} {Z U W S T R V L : Sites}
    {v : Profile} {e w : Grid} {B : Goal} {u : Board} {z' : Tile} {o : Option Sq} {turn : Bool}


open Prefix Shift Attack

def Inside (S : Sites) (v : Profile) := ∀ i, ¬S i → v i=0

theorem Inside.add (ok : Inside S v) (sk : S k) : Inside S (UT3.Kernel.add k v) := by
  intro i no
  rw [add_other (show i≠k by grind),ok i no]

theorem beginSafe (g : Web e h b W S) (time : n≤supply e S h)
    (send : ∀ k, e h k → S k → Secure n (erase e h k) (some k) (Inside (plus S h))) :
    Defend n e (aim e h) (Inside (plus S h)) := by
  intro B play
  by_cases zero : n=0
  · exact ⟨nilV,play.1 zero,by simp [Inside,nilV]⟩
  obtain ⟨k,hk,sk⟩ := pick (S:=fun i => e h i ∧ S i) (by unfold supply at time;omega)
  have kh := g.toLayout.away (i:=k) (.inl (g.sub _ sk))
  exact send k hk sk _ (play.next hk ⟨k,g.loops k (g.sub _ sk),by grind⟩)

theorem keepSafe (g : Web e h b W S) (time : n≤supply e S h) (hk : e h k) (sk : S k) :
    Secure n (erase e h k) (some k) (Inside (plus S h)) := by
  induction n generalizing e k with
  | zero => exact fun _ play => ⟨nilV,play,by simp [Inside,nilV]⟩
  | succ n ih =>
    intro B play
    rcases play.at with stop|⟨j,x,reply⟩
    · exact ⟨nilV,stop,by simp [Inside,nilV]⟩
    have kh := g.toLayout.away (i:=k) (.inl (g.sub _ sk))
    have drop : n ≤ supply (both e h k) S h := by
      have cut := supply_cut e h k S
      have le : supply e (without S k) h ≤ supply (both e h k) S h := by
        apply size_mono
        unfold both erase without;grind
      omega
    have live : plus S h k := .inl sk
    by_cases jh : j=h
    · subst j
      have new := g.pair (Ne.symm kh)
      obtain ⟨v,hv,c⟩ := beginSafe new drop (fun _ a p => ih new drop a p) _ reply
      exact ⟨_,hv,c.add live⟩
    by_cases jk : j=k
    · subst j
      have back : erase (erase e h k) k k k h := ⟨⟨(g.sym _ _).mp hk,by grind⟩,by grind⟩
      let F := erase (erase (erase e h k) k k) k h
      have flip : ∀ q, F h q ↔ F q h := by
        intro q;have := g.sym h q
        unfold F erase;grind
      have hh : ¬F h h := fun z => g.nh (g.top h z.1.1.1)
      have le : supply (both e h k) S h ≤ size (F h) := by
        apply size_mono
        unfold F both erase;grind
      obtain ⟨v,hv,c⟩ := locked hh flip (Nat.le_trans drop le) _ (reply.here back)
      have good : Inside (plus S h) v := fun i no => c i (fun eq => no (.inr eq))
      exact ⟨_,hv,good.add live⟩
    have back : erase (erase e h k) k j j k := ⟨⟨(g.sym _ _).mp x.1,by grind⟩,by grind⟩
    let F := both e k j
    have new := g.pair (Ne.symm jk)
    have same : F h = e h := by funext i; unfold F both erase;grind
    have enough : n≤supply F S h := by unfold supply at *;rw [same];omega
    have eq : erase (erase (erase e h k) k j) j k = erase F h k := by
      apply grid_eq
      unfold F both erase;grind
    have after := reply.here back
    have free : erase F h k k k := ⟨new.loops _ (g.sub _ sk),by grind⟩
    rw [eq,aim_open free] at after
    obtain ⟨v,hv,c⟩ := ih new enough (by change F h k;rw [same];exact hk) sk _ after
    exact ⟨_,hv,c.add live⟩

theorem four (t : Duel u b d U (ordinary b d)) : ¬Force 9 false u := by
  intro win
  have act := no_force_first (n:=4) win t.live
  rw [t.act,t.slots] at act
  obtain ⟨p,wp⟩ := pick (S:=ordinary b d) (by rw [t.op.ordinary6];decide)
  obtain ⟨S,g,safe,_⟩ := one4 t.op wp
  have web := g.web t.left t.right
  have enough : 4 ≤ supply (fans d b (ordinary b d) U (ordinary b d)) S d := by
    rw [← g.four]
    exact size_mono fun i hi => ⟨.inr (.inl ⟨rfl,g.sub i hi⟩),hi⟩
  obtain ⟨v,⟨l,hl,price⟩,ins⟩ := beginSafe web enough (fun _ y s => keepSafe web enough y s) _ act
  apply safe l hl
  intro i hi
  apply Classical.byContradiction
  intro no
  have := ins i no
  have := t.basic i (fun eq => no (.inr eq))
  have := (price i hi).1
  omega


theorem afterO {s : Move} (t : Once u b d d U) (high : Force (2*(6+size U)) false u)
    (leg : s∈u.moves) : Force (2*(5+size U)+1) true (u.play false s) ∧
      ¬(u.play false s).won true=true := by
  refine ⟨pass (high.weaken (by omega)) (no_x_win t.basic) leg,?_⟩
  apply no_x_win
  intro i
  exact Nat.le_trans (t.basic i) (by simpa using cost_step leg false i)

theorem nextD (t : Once u b d d U) (high : Force (2*(6+size U)) false u) (up : U p) :
    (b,p)∈u.moves ∧
    (∀ m, Best (u.play false (b,p)) (2*(5+size U)) m ↔ m=(p,b)) ∧
    Once (pairPlay u b p p b) b d d (without U p) ∧
    Force (2*(6+size (without U p))) false (pairPlay u b p p b) := by
  have wp := t.sub _ up
  have pb := wp.1.2
  have pd := wp.2
  have p4 := wp.1.1
  have y : grid u b p := by
    rw [t.slots]
    unfold beforeSecond edge fans;grind
  have o := (move_iff _ _ _).mpr ⟨.inr (t.act.trans (aim_open y)),y⟩
  obtain ⟨win,live⟩ := afterO t high o
  have correct := Late.single (move:=(p,b)) win live (fun m best => Prod.ext
    (normal t up best).1 (normal t up best).2)
  obtain ⟨x,success⟩ := (correct _).mpr rfl
  have drop : size (without U p)+1=size U := drop_eq up
  refine ⟨o,correct,⟨t.op,t.special,fun i hi => t.sub i hi.1,?_,next_active _ _ _ _,?_,?_,?_⟩,
    success.weaken (by omega)⟩
  · rw [pairPlay,grid_play x,grid_play o,t.slots]
    apply grid_eq
    have nb : ¬ordinary b d b := by simp [ordinary,outer,others]
    have bd := t.op.1.2.2
    unfold beforeSecond fans edge erase without
    grind
  · intro i
    have z := cost_pair o x i
    by_cases ip : i=p
    · subst i;have := t.two p (.inr up);simp at z;omega
    rw [ite_eq_right ip,Nat.add_zero] at z
    exact Nat.le_trans (t.basic i) z
  · intro i hi
    have ip : i≠p := by unfold without at hi;grind
    have z := cost_pair o x i
    rw [ite_eq_right ip,Nat.add_zero] at z
    exact Nat.le_trans (t.two _ (hi.imp_right And.left)) z
  have z := cost_pair o x 4
  rw [ite_eq_right (Ne.symm p4),Nat.add_zero] at z
  exact Nat.le_trans t.ban z

theorem holdD (t : Once u b d d U) (high : Force (2*(6+size U)) false u) :
    ExactLeft (2*(6+size U)) false u := by
  induction num : size U generalizing U u with
  | zero =>
    have o := t.second.1
    obtain ⟨win,safe⟩ := afterO t high o
    have correct := Late.single win safe t.chooseD
    have keep := (correct _).mpr rfl
    have low : ExactLeft (2*(5+size U)) false (pairPlay u b d d d) := by
      refine ⟨keep.2,?_⟩
      intro m hm w
      exact four t.second.2.2 (w.weaken (by omega))
    have val := prior win safe t.chooseD low
    rw [num] at val high
    exact next_time high (no_x_win t.basic) o val
  | succ n ih =>
    obtain ⟨p,hp⟩ := pick (S:=U) (by omega)
    obtain ⟨o,correct,after,keep⟩ := nextD t high hp
    obtain ⟨win,safe⟩ := afterO t high o
    have drop : size (without U p)+1=size U := drop_eq hp
    have val := ih after keep (by omega)
    rw [show 2*(5+size U)=2*(6+n) by omega] at win correct
    have left := prior win safe (fun m => (correct m).mp) val
    rw [show 2*(6+(n+1))=2*(6+n)+2 by omega]
    exact next_time (high.weaken (by omega)) (no_x_win t.basic) o left

#print axioms holdD


end Three
end
end UT3.Kernel
