import UT3.Kernel.AfterFour

/-! Taking an unaligned spent loop can lose a full move to O. To cover a new loop we also need the possible counterwin by O. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Three
open Guard Late

variable {a b c d f g h i j k p q r t x y z : Sq} {m n l : Nat} {Z U W S T R V L : Sites}
    {v : Profile} {e w : Grid} {B : Goal} {u : Board} {z' : Tile} {o : Option Sq} {turn : Bool}


open Shift Attack

theorem Freed.mid (t : Freed u b U) (need : UT3.Kernel.Budget u n v) (tiny : n<32)
    (cap : Mid 4 b U v) : False := by
  obtain ⟨l,hl,pay⟩ := need
  apply cap l hl
  intro i hi
  obtain ⟨low,up⟩ := pay i hi
  by_cases ib : i=b
  · exact .inl ⟨ib,Nat.le_trans (t.two i (.inl ib)) low⟩
  have i4 : i≠4 := by
    intro eq
    subst i
    unfold charge at low
    rw [show cost (u.atF 4) = smallCost (u.atF 4) from infoCost.property _] at low
    simp [smallCost,t.full] at low
    omega
  exact .inr ⟨⟨i4,ib⟩,Nat.le_trans (t.basic _) low,fun ui => Nat.le_trans (t.two _ (.inr ui)) low⟩

theorem Freed.loopOnly (t : Freed u b U) (oh : others 4 b h) (spent : ¬U h)
    (act : u.active=some h) (leg : (i,j)∈u.moves)
    (win : Force (2*(5+size U)) false (u.play true (i,j))) : i=h ∧ j=h := by
  obtain ⟨ok,slot⟩ := (move_iff _ _ _).mp leg
  rw [act,allows_some] at ok
  subst i
  refine ⟨rfl,?_⟩
  apply Classical.byContradiction
  intro ne
  rw [t.slots] at slot
  have oj : others 4 b j := by
    have hb := oh.2
    unfold wheel at slot;grind
  have replies := chosen leg win
  rw [t.slots] at replies
  obtain ⟨v,hv,cap⟩ := across t.sub t.ne oh oj (Ne.symm ne) (Nat.le_refl _) _ replies
  have := size_bound U
  exact t.mid hv (by omega) cap

theorem night (x : (i,j)∈u.moves) (high : Force (2*(n+1)) false u)
    (safe : ¬u.won true=true) (alive : ¬(u.play false (i,j)).won true=true) :
    ∃ k p, (k,p)∈(u.play false (i,j)).moves ∧
      Force (2*n) false ((u.play false (i,j)).play true (k,p)) := by
  rw [Nat.mul_succ] at high
  obtain ⟨k,p,ok,slot,win⟩ := force_take (pass high safe x) alive
  exact ⟨k,p,(move_iff _ _ _).mpr ⟨ok,slot⟩,win⟩

theorem Freed.relay (t : Freed u b U) (uh : U h) (x : (h,b)∈u.moves)
    (win : Force (2*(5+size U)) false (u.play true (h,b))) :
    let w := (u.play true (h,b)).play false (b,h)
    Freed w b (without U h) ∧ (h,h)∈w.moves ∧
      Force (2*(5+size (without U h))) false (w.play true (h,h)) := by
  have drop : size (without U h)+1=size U := drop_eq uh
  have oh := t.sub _ uh
  have hb := oh.2
  have slot : grid (u.play true (h,b)) b h := by
    rw [grid_play x,t.slots]
    exact ⟨.inr (.inl ⟨rfl,uh⟩),by grind⟩
  have y := (move_iff _ _ _).mpr ⟨.inr ((next_active u true h b).trans (aim_open slot)),slot⟩
  have q := t.reply uh x y
  have safe : ¬(u.play true (h,b)).won true=true := by
    apply no_x_win
    intro i
    have c := cost_step x true i
    by_cases ih : i=h
    · subst i;have := t.two _ (.inr uh);simp at c;omega
    have := t.basic i;simp [ih] at c;omega
  rw [← drop,← Nat.add_assoc] at win
  obtain ⟨i,j,leg,force⟩ := night y win safe (no_x_win q.basic)
  have act := next_active (u.play true (h,b)) false b h
  have loop : grid ((u.play true (h,b)).play false (b,h)) h h := by
    rw [q.slots];exact .inl ⟨oh,oh⟩
  obtain ⟨rfl,rfl⟩ := q.loopOnly oh (by simp [without]) (act.trans (aim_open loop)) leg force
  exact ⟨q,leg,force⟩

structure Selection (b h : Sq) (U S : Sites) : Prop extends Layout h b (ordinary b h) S where
  safe : noLine (plus S h)
  spread : ∀ i, ordinary b h i → ¬S i → U i

theorem Selection.start (g : Selection b h U S) (sub : ∀ i, U i → ordinary b h i)
    (slots : grid u=fans h b (ordinary b h) U (ordinary b h)) (act : u.active=aim (grid u) h)
    (wait : Poised u h b S (plus (ordinary b h) b)) :
    ¬Force (2*(5+size U)) false u := by
  intro win
  have f : Fresh h b (ordinary b h) (ordinary b h) S U (ordinary b h) :=
    Fresh.whole ⟨g.toLayout,sub,fun _ a => a⟩ (fun i t => ⟨g.spread _ t.1 t.2,t.1⟩)
  apply f.resist (n:=5+size U) (by rw [g.six];omega)
  exact ⟨u,wait,by have := size_bound U;omega,slots,by rw [act,slots],win.weaken (by simp)⟩

theorem Freed.spent (t : Freed u b U) (oh : others 4 b h) (spent : ¬U h)
    (flat : noLine (trio 4 b h)) (g : Selection b h U S) (x : (h,h)∈u.moves) :
    ¬ Force (2*(5+size U)) false (u.play true (h,h)) := by
  let L := plus (ordinary b h) b
  have sub : ∀ i, U i → ordinary b h i := by
    intro i ui
    exact ⟨t.sub _ ui,fun eq => spent (eq ▸ ui)⟩
  have dry : Dry u h b S L := by
    refine ⟨t.toStamp.label h,flat,t.basic,?_,.inl g.safe⟩
    intro i _ no a
    exact .inl (t.two _ (a.elim (fun w => .inr (g.spread _ w no)) Or.inl))
  have step := dry.hit (T:=L) x (.inl rfl) (.inl g.safe) (fun _ n _ t => ⟨n,t⟩)
  apply g.start sub _ (next_active _ _ _ _) (.inl step)
  rw [grid_play x,t.slots]
  apply grid_eq
  have hb := oh.2
  unfold erase wheel fans ordinary outer;grind


structure Returned (u : Board) (b h : Sq) (U : Sites) : Prop where
  hb : others 4 b h
  mid : owner (u.atF 4)=2
  marks : Marks u b h
  single : ∀ j, digit (u.atF b) j=1 → pair b h j
  high : Reliable (u.atF h)
  low : Reliable (u.atF b)
  first : digit (u.atF h) b=2
  second : digit (u.atF b) 4=2
  sub : ∀ i, U i → ordinary b h i
  slots : grid u=fans h b (ordinary b h) U (ordinary b h)
  act : u.active=aim (grid u) h
  one : ∀ i, 1 ≤ charge u i
  two : ∀ i, U i → 2 ≤ charge u i

theorem Freed.freshAt (bound : n≤5) (t : Freed u b U) (uh : U h) (x : (h,h)∈u.moves)
    (win : Force (2*(n+size U)) false (u.play true (h,h))) :
    let w := pairPlay (u.play true (h,h)) h b b h
    Returned w b h (without U h) ∧ Force (2*(n+size (without U h))) false w := by
  have drop : size (without U h)+1=size U := drop_eq uh
  have oh := t.sub _ uh
  have hb := oh.2
  have h4 := oh.1
  have bh := Ne.symm hb
  have b4 := Ne.symm t.ne
  let W := ordinary b h
  let T := without U h
  let F := fans h b W T W
  let a := u.play true (h,h)
  let v := a.play false (h,b)
  have slot : grid a h b := by
    unfold a
    rw [grid_play x,t.slots]
    exact ⟨.inr (.inr ⟨rfl,uh⟩),by grind⟩
  have y : (h,b)∈a.moves :=
    (move_iff _ _ _).mpr ⟨.inr ((next_active u true h h).trans (aim_open slot)),slot⟩
  have sub : ∀ i, T i → W i := fun i ui => ⟨t.sub _ ui.1,ui.2⟩
  have localRack : Rack h b W T :=
    ⟨sub,bh,by simp [W,ordinary,outer,others],by simp [W,ordinary,outer],
      num_outer ⟨t.ne,Ne.symm h4,bh⟩⟩
  have slots : grid v=edge F b h := by
    unfold v a
    rw [grid_play y,grid_play x,t.slots]
    apply grid_eq
    have ub : ¬U b := fun v => (t.sub _ v).2 rfl
    unfold F W T wheel fans ordinary outer edge erase without others;grind
  have here : v.active=some b :=
    (next_active _ _ _ _).trans (aim_open (show grid v b h by rw [slots];exact .inr ⟨rfl,rfl⟩))
  have low (i : Sq) : charge u i ≤ charge a i + (if i=h then 1 else 0) := by
    simpa [a] using cost_step x true i
  have a1 (i : Sq) : 1 ≤ charge a i := by
    have z := low i
    by_cases ih : i=h
    · subst i;have := t.two _ (.inr uh);simp at z;omega
    have := t.basic i;simp [ih] at z;omega
  have v1 (i : Sq) : 1 ≤ charge v i := Nat.le_trans (a1 i) (by simpa [v] using cost_step y false i)
  have v2 (i : Sq) (hi : i=b ∨ T i) : 2 ≤ charge v i := by
    have z := low i
    have ih : i≠h := by unfold T without at hi;grind
    have c : i=b ∨ U i := hi.imp_right And.left
    simp [ih] at z
    exact Nat.le_trans (Nat.le_trans (t.two _ c) z) (by simpa [v] using cost_step y false i)
  rw [← drop,← Nat.add_assoc] at win
  obtain ⟨i,j,z,wins⟩ := night y win (no_x_win a1) (no_x_win v1)
  obtain ⟨rfl,rfl⟩ := localRack.only slots here v2 (fun i _ => v1 i)
    (n:=n+size T) (by omega) z wins
  let w := v.play true (i,j)
  have step (k : Sq) : charge v k ≤ charge w k + (if k=i then 1 else 0) := by
    simpa [w] using cost_step z true k
  have new : grid w=F := by
    unfold w
    rw [grid_play z,slots]
    exact remove_edge (by unfold F W T fans ordinary outer others without;grind)
  have r : Reliable (v.atF j) := by
    have no : owner (a.atF j)≠1 := by
      intro yes
      have := a1 j
      unfold charge at this
      rw [owner_zero yes] at this;omega
    have same : v.atF j = put (a.atF j) false i := by simp [v,Board.atF,Board.play]
    rw [same]
    exact Reliable.send (legal_parts y).2 no
  have bvalid : Reliable (v.atF i) := by
    unfold v a
    rw [untouched _ false bh,untouched _ true bh]
    exact t.boss
  have m : Marks w i j :=
    (((t.toStamp.label j).step (turn:=true) x (by simp [trio])).step (turn:=false) y
      (by simp)).step z (by simp [trio])
  refine ⟨⟨oh,?_,m,?_,?_,bvalid.stayO z,?_,?_,sub,new,next_active _ _ _ _,?_,?_⟩,wins⟩
  · change owner (w.atF 4)=2
    unfold w v a
    rw [untouched _ true t.ne,untouched _ false (Ne.symm h4),untouched _ true (Ne.symm h4)]
    exact t.full
  · intro p xp
    change digit (w.atF i) p=1 at xp
    unfold w at xp
    rw [cells_after z] at xp
    split at xp
    · exact .inr (by grind)
    change digit (v.atF i) p=1 at xp
    unfold v a at xp
    rw [untouched _ false bh,untouched _ true bh] at xp
    exact .inl (t.single _ xp)
  · change Reliable (w.atF j)
    unfold w;rw [untouched _ true hb];exact r
  · change digit (w.atF j) i=2
    unfold w v
    rw [untouched _ true hb,cells_after y];simp [color]
  · change digit (w.atF i) 4=2
    unfold w
    rw [cells_after z]
    simp [Ne.symm h4]
    unfold a
    rw [untouched _ false bh,untouched _ true bh];exact t.four
  · intro k
    have z1 := step k
    by_cases ki : k=i
    · subst k;have := v2 i (.inl rfl);simp at z1;change 1 ≤ charge w i;omega
    have := v1 k;simp [ki] at z1;change 1 ≤ charge w k;omega
  intro k tk
  have z1 := step k
  have ki := (sub _ tk).1.2
  simp [ki] at z1
  exact Nat.le_trans (v2 _ (.inr tk)) z1

theorem Freed.fresh (t : Freed u b U) (uh : U h) (x : (h,h)∈u.moves)
    (win : Force (2*(5+size U)) false (u.play true (h,h))) :
    let w := pairPlay (u.play true (h,h)) h b b h
    Returned w b h (without U h) ∧ Force (2*(5+size (without U h))) false w := by
  exact t.freshAt (Nat.le_refl 5) uh x win

#print axioms Freed.fresh


end Three
end
end UT3.Kernel
