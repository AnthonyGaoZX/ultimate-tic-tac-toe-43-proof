import UT3.Kernel.FiveOnly

/-! Try hb with h different from the opposite field. O can defer bh and remove all remaining pairs while b cannot belong to a winning line. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Three
open Guard Late

variable {a b c d f g h i j k p q r t x y z : Sq} {m n l : Nat} {Z U W S T R V L : Sites}
    {v : Profile} {e w : Grid} {B : Goal} {u : Board} {z' : Tile} {o : Option Sq} {turn : Bool}


open Shift Attack Prefix

structure Aside (u : Board) (b h : Sq) (U : Sites) : Prop extends Stamp u b where
  ne : (4 : Sq)≠b
  oh : others 4 b h
  sub : ∀ i, U i → ordinary b h i
  slots : grid u=edge (wheel 4 b U) b h
  act : u.active=aim (grid u) b
  basic : ∀ i, 1≤charge u i
  two : ∀ i, i=b ∨ U i → 2≤charge u i
  four : digit (u.atF b) 4=2

theorem Freed.odd (t : Freed u b U) (uh : U h) (x : (h,b)∈u.moves) :
    Aside (u.play true (h,b)) b h (without U h) := by
  have oh := t.sub _ uh
  have hb := oh.2
  refine ⟨t.toStamp.back x oh.1 hb,t.ne,oh,fun i hi => ⟨t.sub _ hi.1,hi.2⟩,?_,
    next_active _ _ _ _,?_,?_,?_⟩
  · rw [grid_play x,t.slots]
    apply grid_eq
    unfold edge wheel erase without others;grind
  · intro i
    have a := cost_step x true i
    by_cases ih : i=h
    · subst i;have := t.two _ (.inr uh);simp at a;omega
    have := t.basic i;simp [ih] at a;omega
  · intro i hi
    have ih : i≠h := by unfold without at hi;grind
    have a := cost_step x true i
    have c := t.two i (hi.imp_right And.left)
    simp [ih] at a;omega
  rw [untouched _ _ (Ne.symm hb)]
  exact t.four

theorem Aside.finish (t : Aside u b h U) (flat : noLine (trio 4 b h)) :
    ¬Force 12 false u := by
  intro win
  have slot : grid u b h := by rw [t.slots];exact .inr ⟨rfl,rfl⟩
  have leg := (move_iff _ _ _).mpr ⟨.inr (t.act.trans (aim_open slot)),slot⟩
  let w := u.play false (b,h)
  have spent : ¬U h := fun v => (t.sub _ v).2 rfl
  have oh := t.oh
  have mesh : grid w=wheel 4 b U := by
    rw [show grid w=_ from grid_play leg false,t.slots]
    apply grid_eq
    have hb := oh.2
    unfold erase edge wheel others;grind
  have rise (i : Sq) : charge u i ≤ charge w i := by simpa [w] using cost_step leg false i
  have no : owner (u.atF b)≠1 := by
    intro yes
    have q := t.basic b
    unfold charge at q;rw [owner_zero yes] at q;omega
  have next : Freed w b U := by
    refine ⟨t.toStamp.send leg (Ne.symm t.ne),t.ne,fun i hi => (t.sub _ hi).1,mesh,
      fun i => Nat.le_trans (t.basic i) (rise i),fun i mi => Nat.le_trans (t.two _ mi) (rise i),?_,?_⟩
    · have eq : w.atF b = put (u.atF b) false h := by simp [w,Board.atF,Board.play]
      rw [eq];exact Reliable.send (legal_parts leg).2 no
    simp [w,cells_after leg,Ne.symm oh.1,t.four]
  obtain ⟨i,j,step,high⟩ := night (n:=5) leg win (no_x_win t.basic) (no_x_win next.basic)
  have live : grid w h h := by rw [mesh];exact .inl ⟨oh,oh⟩
  obtain ⟨rfl,rfl⟩ := next.loopOnly oh spent ((next_active _ _ _ _).trans (aim_open live))
    step (high.weaken (by omega))
  exact next.five oh spent flat step high

theorem Aside.out (t : Aside u b h U) (up : U p) :
    (b,p)∈u.moves ∧ (u.play false (b,p)).active=some p := by
  have op := (t.sub _ up).1
  have pb := op.2
  have slot : grid u b p := by rw [t.slots]; exact .inl (.inr (.inl ⟨rfl,up⟩))
  have o := (move_iff _ _ _).mpr ⟨.inr (t.act.trans (aim_open slot)),slot⟩
  have loop : grid (u.play false (b,p)) p p := by
    rw [grid_play o,t.slots]; exact ⟨.inl (.inl ⟨op,op⟩),by grind⟩
  exact ⟨o,(next_active _ _ _ _).trans (aim_open loop)⟩

theorem Aside.next (t : Aside u b h U) (up : U p) (x : (p,b)∈(u.play false (b,p)).moves) :
    Aside (pairPlay u b p p b) b h (without U p) := by
  have o := (t.out up).1
  have wp := t.sub _ up
  have pb := wp.1.2
  have p4 := wp.1.1
  have ph := wp.2
  have ne := t.ne
  refine ⟨(t.toStamp.send o (Ne.symm ne)).back x p4 pb,ne,t.oh,fun i hi => t.sub i hi.1,
    ?_,next_active _ _ _ _,?_,?_,?_⟩
  · rw [pairPlay,grid_play x,grid_play o,t.slots]
    apply grid_eq;unfold edge wheel erase without others;grind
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
  simp [pairPlay,untouched _ true (Ne.symm pb),cells_after o,Ne.symm p4,t.four]


def Shields (u : Board) (b h : Sq) := charge u b < 32 → ∀ i, ¬through b i h

theorem Aside.forceBack (t : Aside u b h U) (up : U p)
    (safe : Shields (u.play false (b,p)) b h)
    (step : (i,j)∈(u.play false (b,p)).moves)
    (ok : Force (2*(5+size U)) false ((u.play false (b,p)).play true (i,j))) : i=p ∧ j=b := by
  obtain ⟨o,act⟩ := t.out up
  obtain ⟨allow,y⟩ := (move_iff _ _ _).mp step
  rw [act,allows_some] at allow
  subst i
  refine ⟨rfl,?_⟩
  apply Classical.byContradiction
  intro jb
  let w := u.play false (b,p)
  have raise (r : Sq) : charge u r ≤ charge w r := by simpa [w] using cost_step o false r
  have block (v : Profile) (m : Kernel.Budget w (5+size U+1) v)
      (bad : MidIf (charge w b<32) 4 b U v) : False := by
    obtain ⟨l,hl,pay⟩ := m
    apply bad l hl
    intro r hr
    obtain ⟨lo,hi⟩ := pay r hr
    have old := Nat.le_trans (raise r) lo
    have := size_bound U
    by_cases rb : r=b
    · subst r
      exact .inl ⟨rfl,by omega,Nat.le_trans (t.two b (.inl rfl)) old⟩
    have rf : r≠4 := by
      rintro rfl
      unfold charge at old
      rw [show cost (u.atF _) = smallCost (u.atF _) from infoCost.property _] at old
      simp [smallCost,t.full] at old
      omega
    exact .inr ⟨⟨rf,rb⟩,Nat.le_trans (t.basic _) old,fun ur => Nat.le_trans (t.two _ (.inr ur)) old⟩
  have reply := chosen step ok
  rw [grid_play o,t.slots] at reply y
  have oh := t.oh
  have hb := oh.2
  have h4 := oh.1
  have ne := t.ne
  have nh : ¬U h := fun v => (t.sub _ v).2 rfl
  have pb := (t.sub _ up).1.2
  have oj : others 4 b j := by have s := y.1;unfold edge wheel at s;grind
  by_cases jh : j=h
  · subst j
    have g : Rack h b (ordinary b h) U :=
      ⟨t.sub,Ne.symm hb,by simp [ordinary,outer,others],by simp [ordinary,outer],
        num_outer ⟨ne,Ne.symm h4,Ne.symm hb⟩⟩
    have eq : wheel 4 b U = edge (fans h b (ordinary b h) U (ordinary b h)) h h := by
      apply grid_eq;unfold wheel edge fans ordinary outer others;grind
    rw [eq] at reply
    obtain ⟨v,hv,c⟩ := g.toH (n:=5+size U) up (by omega) _ reply
    apply block _ hv
    apply (noLine.pair h p).sub
    intro r hr
    by_cases rh : r=h
    · exact .inl rh
    by_cases rp : r=p
    · exact .inr rp
    obtain ⟨one,zero⟩ := c _ rh rp
    rw [add_other rp] at hr
    by_cases ur : U r <;> grind
  have diff : different 4 b j := ⟨ne,Ne.symm oj.1,Ne.symm oj.2⟩
  have dest : Fits (charge w b<32) 4 b j h := .inr ⟨⟨oh,Ne.symm jh⟩,fun z => safe z j⟩
  obtain ⟨v,hv,c⟩ := other_exit_if diff (fun i x => (t.sub _ x).1) dest nh up (Nat.le_refl _) reply
  exact block _ hv c

theorem Aside.decay (t : Aside u b h U) (up : U p)
    (safe : Shields (u.play false (b,p)) b h) (win : Force (2*(6+size U)) false u) :
    Aside (pairPlay u b p p b) b h (without U p) ∧ Shields (pairPlay u b p p b) b h ∧
      Force (2*(6+size (without U p))) false (pairPlay u b p p b) := by
  have o := (t.out up).1
  have one (i : Sq) : 1≤charge (u.play false (b,p)) i :=
    Nat.le_trans (t.basic i) (by simpa using cost_step o false i)
  obtain ⟨i,j,step,ok⟩ := night (n:=5+size U) o (win.weaken (by omega))
    (no_x_win t.basic) (no_x_win one)
  obtain ⟨rfl,rfl⟩ := t.forceBack up safe step ok
  have drop : size (without U i)+1=size U := drop_eq up
  have ib := (t.sub _ up).1.2
  exact ⟨t.next up step,by simpa [Shields,pairPlay,charge,untouched _ true (Ne.symm ib)] using safe,
    ok.weaken (by omega)⟩

theorem Aside.wait (t : Aside u b h U) (safe : Shields u b h)
    (flat : noLine (trio 4 b h)) : ¬Force (2*(6+size U)) false u := by
  induction num : size U generalizing U u with
  | zero => exact t.finish flat
  | succ n ih =>
    intro win
    obtain ⟨k,uk⟩ := pick (S:=U) (by omega)
    have o := (t.out uk).1
    have more : charge u b ≤ charge (u.play false (b,k)) b := by simpa using cost_step o false b
    have keep : Shields (u.play false (b,k)) b h := fun z => safe (by omega)
    obtain ⟨new,fs,w⟩ := t.decay uk keep (win.weaken (by omega))
    have drop : size (without U k)+1=size U := drop_eq uk
    exact ih new fs (by omega) (w.weaken (by omega))

#print axioms Aside.wait


end Three
end
end UT3.Kernel
