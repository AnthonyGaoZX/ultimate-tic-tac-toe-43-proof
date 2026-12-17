import UT3.Kernel.Eleven

/-! Once b is exhausted, X has at most five further turns. Choose between two no-line sets after the first reply. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Three
open Guard Late

variable {a b c d f g h i j k p q r t x y z : Sq} {m n l : Nat} {Z U W S T R V L : Sites}
    {v : Profile} {e w : Grid} {B : Goal} {u : Board} {z' : Tile} {o : Option Sq} {turn : Bool}


open Prefix Shift Attack

def doubleSets : List (Sq × Nat × Nat) := [
  (3,170,226),(5,228,396),(3,170,226),(1,226,228),(7,396,270),(7,142,78),(5,170,142),(6,78,270),(5,170,142),
  (5,228,396),(0,393,228),(3,393,225),(6,228,165),(2,396,225),(8,393,141),(0,165,172),(0,297,108),(2,141,169),
  (3,170,226),(3,393,225),(1,170,393),(0,291,226),(1,99,225),(3,393,387),(3,170,291),(8,291,99),(3,170,99),
  (1,226,228),(2,228,225),(1,226,225),(0,291,226),(1,99,225),(0,387,198),(1,291,165),(8,291,99),(6,99,163),
  (3,170,226),(0,393,228),(1,170,393),(0,291,226),(2,396,99),(0,393,142),(5,170,142),(0,291,78),(5,170,142),
  (2,396,394),(0,393,396),(0,393,330),(0,387,198),(7,396,270),(0,393,142),(7,142,270),(6,78,270),(7,142,78),
  (1,170,396),(0,393,396),(1,170,393),(5,291,387),(7,396,270),(0,393,142),(5,170,142),(0,291,270),(5,170,142),
  (6,354,298),(0,297,108),(8,330,106),(0,291,354),(0,99,270),(2,78,330),(0,291,270),(0,291,78),(2,78,99),
  (3,170,226),(2,228,225),(3,170,226),(1,226,228),(1,99,225),(7,142,78),(5,170,142),(2,78,99),(5,170,142)]

def good4 (m : Nat) (b h : Sq) : Prop :=
  member m b=false ∧ member m h=false ∧ member m 4=false ∧ countCode m=4 ∧ aligns (extend m h)=false

instance (m : Nat) (b h : Sq) : Decidable (good4 m b h) := by unfold good4; infer_instance

set_option maxHeartbeats 1200000 in
theorem twoSets : ∀ b h : Sq, b≠4 → others 4 b h →
    let (k,m,t) := doubleSets.getD (9*b.val+h.val) (0,0,0)
    good4 m b h ∧ good4 t b h ∧ member m k=true ∧ member t k=false := by
  unfold others
  decide +kernel

theorem square4 (b4 : b≠4) (oh : others 4 b h)
    (mb : member m b=false) (mh : member m h=false) (m4 : member m 4=false)
    (num : countCode m=4) :
    Layout h b (ordinary b h) (fun i => member m i=true) := by
  refine ⟨?_,Ne.symm oh.2,by simp [ordinary,outer,others],by simp [ordinary,outer],
    num_outer ⟨Ne.symm b4,Ne.symm oh.1,Ne.symm oh.2⟩,?_⟩
  · intro i si
    unfold ordinary outer others;grind
  have eq (j) : bit (member m j = true) = if member m j then 1 else 0 := by
    cases member m j <;> simp
  simp only [size,eq]
  exact num

theorem good4.use (t : good4 m b h) (b4 : b≠4) (oh : others 4 b h) :
    Layout h b (ordinary b h) (fun i => member m i=true) ∧
    noLine (plus (fun i => member m i=true) h) := by
  obtain ⟨mb,mh,m4,x,no⟩ := t
  refine ⟨square4 b4 oh mb mh m4 x,?_⟩
  intro l hl hit
  have := (extend_iff m h).mpr ⟨l,hl,hit⟩
  grind

theorem twoChoices (b4 : b≠4) (oh : others 4 b h) :
    ∃ S T k, Layout h b (ordinary b h) S ∧ Layout h b (ordinary b h) T ∧
      noLine (plus S h) ∧ noLine (plus T h) ∧ S k ∧ ¬T k := by
  have t := twoSets _ _ b4 oh
  generalize doubleSets.getD (9*b.val+h.val) (0,0,0) = r at t
  obtain ⟨k,m,q⟩ := r
  obtain ⟨l1,l2,v,w⟩ := t
  obtain ⟨a,n1⟩ := l1.use b4 oh
  obtain ⟨z,n2⟩ := l2.use b4 oh
  exact ⟨_,_,k,a,z,n1,n2,v,by simp [w]⟩

#print axioms twoChoices


theorem againstInside (safe : noLine S) (one : ∀ i, 1 ≤ charge u i)
    (hv : Kernel.Budget u n v) (ins : Inside S v) : False := by
  obtain ⟨l,hl,pay⟩ := hv
  apply safe l hl
  intro i hi
  apply Classical.byContradiction
  intro bad
  have := ins _ bad
  have := (pay _ hi).1
  have := one i
  omega

theorem offHub (g : Web e h b W S) (many : n ≤ supply e S h) (hk : e h k) (sk : S k) (spare : n<size (e h))
    (x : erase e h k k j) (jh : j≠h)
    (reply : Replies n (erase (erase e h k) k j) (aim (erase (erase e h k) k j) j) B) :
    ∃ v, B v ∧ Inside (plus S h) v := by
  have kh := g.toLayout.away (i:=k) (.inl (g.sub _ sk))
  by_cases jk : j=k
  · subst j
    have back : erase (erase e h k) k k k h := ⟨⟨(g.sym _ _).mp hk,by grind⟩,by grind⟩
    let F := erase (erase (erase e h k) k k) k h
    have flip : ∀ q, F h q ↔ F q h := by intro q;have := g.sym h q;unfold F erase;grind
    have hh : ¬F h h := fun z => g.nh (g.top h z.1.1.1)
    have same : F h = both e h k h := by funext i;unfold F both erase;grind
    have big : n≤size (F h) := by have := g.drop hk;rw [same];omega
    obtain ⟨v,hv,c⟩ := locked hh flip big _ (reply.here back)
    exact ⟨v,hv,fun i no => c i (fun eq => no (.inr eq))⟩
  have back : erase (erase e h k) k j j k := ⟨⟨(g.sym _ _).mp x.1,by grind⟩,by grind⟩
  let F := both e k j
  have new := g.pair (Ne.symm jk)
  have same : F h = e h := by funext i; unfold F both erase;grind
  have enough : n≤supply F S h := by unfold supply at *;rw [same];omega
  have eq : erase (erase (erase e h k) k j) j k = erase F h k := by
    apply grid_eq;unfold F both erase;grind
  have after := reply.here back
  have free : erase F h k k k := ⟨new.loops _ (g.sub _ sk),by grind⟩
  rw [eq,aim_open free] at after
  exact keepSafe new enough (by change F h k;rw [same];exact hk) sk _ after

theorem five (g : Web e h b W S) (f : Web e h b W T) (full : e h=W)
    (safe : noLine (plus S h)) (clean : noLine (plus T h)) (sk : S k) (nk : ¬T k)
    (s : Dry u h b S (fun _ => False)) (slots : grid u=e) (act : u.active=aim (grid u) h) :
    ¬Force 10 false u := by
  intro win
  have hk : e h k := full.symm ▸ g.sub _ sk
  have kh := g.toLayout.away (i:=k) (.inl (g.sub _ sk))
  have o : (h,k)∈u.moves := by
    rw [move_iff,act,slots,aim_open hk,allows_some];exact ⟨rfl,hk⟩
  let w := u.play false (h,k)
  have net : grid w=erase e h k := by rw [show grid w = _ from grid_play o false,slots]
  have one := s.send o
  obtain ⟨i,j,x,ok⟩ := night (n:=4) o win (no_x_win s.one) (no_x_win one.one)
  obtain ⟨legal,y⟩ := (move_iff _ _ _).mp x
  have kk : grid w k k := by rw [net];exact ⟨g.loops _ (g.sub _ sk),by grind⟩
  rw [next_active,aim_open kk,allows_some] at legal
  subst i
  by_cases jh : j=h
  · subst j
    have z := one.hit (T:=fun _ => False) x (.inl rfl) (.inl safe) (fun _ _ _ bad => bad.elim)
    have play := no_force_first (n:=4) (ok.weaken (by omega)) (no_x_win z.one)
    rw [next_active,grid_play x,net] at play
    have new := f.pair (Ne.symm kh)
    have enough : 4 ≤ supply (both e h k) T h := by
      rw [← f.four]
      apply size_mono
      intro i ti
      have ki : k≠i := fun eq => nk (eq.symm ▸ ti)
      have hi : e h i := full.symm ▸ f.sub _ ti
      exact ⟨⟨⟨hi,by grind⟩,by grind⟩,ti⟩
    obtain ⟨v,hv,ins⟩ := beginSafe new enough (fun _ r t => keepSafe new enough r t) _ play
    exact againstInside clean z.one hv ins
  have reply := chosen x ok
  rw [net] at reply y
  have enough : 4 ≤ supply e S h := by
    rw [← g.four]
    exact size_mono fun i si => ⟨full.symm ▸ g.sub _ si,si⟩
  obtain ⟨v,hv,ins⟩ := offHub g enough hk sk (by rw [full,g.six];decide) y jh reply
  exact againstInside safe one.one hv (ins.add (.inl sk))




theorem Freed.five (t : Freed u b U) (oh : others 4 b h) (spent : ¬U h)
    (flat : noLine (trio 4 b h)) (x : (h,h)∈u.moves) : ¬Force 10 false (u.play true (h,h)) := by
  obtain ⟨S,T,k,g,f,safe,clean,sk,nk⟩ := twoChoices (Ne.symm t.ne) oh
  have sub : ∀ i, U i → ordinary b h i := fun i ui =>
    ⟨t.sub _ ui,fun eq => spent (eq ▸ ui)⟩
  have dry : Dry u h b S (fun _ => False) :=
    ⟨t.toStamp.label _,flat,t.basic,fun _ _ _ z => z.elim,.inl safe⟩
  have step := dry.hit (T:=fun _ => False) x (.inl rfl) (.inl safe) (fun _ _ _ z => z.elim)
  apply Three.five (g.web sub (fun _ s => s)) (f.web sub (fun _ s => s)) (g.row sub (fun _ s => s))
    safe clean sk nk step _ (next_active _ _ _ _)
  rw [grid_play x,t.slots]
  apply grid_eq
  have hb := oh.2
  unfold erase wheel fans ordinary outer;grind

#print axioms Freed.five


end Three
end
end UT3.Kernel
