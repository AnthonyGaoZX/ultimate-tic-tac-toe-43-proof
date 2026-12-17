import UT3.Kernel.RemoveHot

/-! Deleting a matched pair hk,kh. If k is hot and k,h do not complete a line with d, then X is forced to play kh. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Three
open Guard Late

variable {a b c d f g h i j k p q r t x y z : Sq} {m n l : Nat} {Z U W S T R V L : Sites}
    {v : Profile} {e w : Grid} {B : Goal} {u : Board} {z' : Tile} {o : Option Sq} {turn : Bool}


open Shift Attack Prefix

structure Lend (u : Board) (b h : Sq) (U R : Sites) : Prop where
  b4 : b≠4
  oh : others 4 b h
  sub : ∀ i, U i → R i
  outer : ∀ i, R i → ordinary b h i
  slots : grid u=fans h b (ordinary b h) U R
  act : u.active=aim (grid u) h
  marks : Marks u b h
  one : ∀ i, 1≤charge u i
  two : ∀ i, U i → 2≤charge u i

structure Carried (u : Board) (b h : Sq) (U R : Sites) : Prop extends Lend u b h U R where
  flat : noLine (trio 4 b h)
  stay : (∀ i, U i → ¬through b h i) → 2≤charge u b

theorem Returned.carry (t : Returned u b h U) (b4 : b≠4) (flat : ¬through 4 b h) :
    Carried u b h U (ordinary b h) := by
  exact ⟨⟨b4,t.hb,t.sub,fun _ a => a,t.slots,t.act,t.marks,t.one,t.two⟩,noLine.three flat,t.still⟩

theorem notTaken (one : 1≤charge u k) (x : (k,j)∈u.moves)
    (flat : noLine (fun i => digit ((u.play true (k,j)).atF k) i=1)) :
    1≤charge (u.play true (k,j)) k := by
  apply low_cost _ flat
  have p : (u.play true (k,j)).atF k = put (u.atF k) true j := by simp [Board.atF,Board.play]
  have old : owner (u.atF k)≠1 := by
    intro bad;unfold charge at one;rw [owner_zero bad] at one;omega
  intro bad
  rw [p] at bad flat
  obtain ⟨cells,update⟩ := put_spec _ true _ (legal_parts x).2
  have hit : aligns (fun i => digit (put (u.atF k) true j) i == 1) = true := by
    rw [update] at bad
    simp [updatedOwner,color] at bad
    simp only [cells]
    grind
  obtain ⟨l,hl,y⟩ := List.any_eq_true.mp hit
  simp at y
  exact flat l hl (fun _ h => by unfold touches at h;grind)

theorem Carried.off (t : Lend u b h U (ordinary b h)) (wk : ordinary b h k)
    (gone : ¬U k) (sum : b.val+d.val=8) (safe : ¬through h k d)
    (o : (h,k)∈u.moves) (x : (k,j)∈(u.play false (h,k)).moves)
    (win : Force (2*(4+size U)) false (pairPlay u h k k j)) : j=h := by
  by_cases jh : j=h
  · exact jh
  let W := ordinary b h
  let w := pairPlay u h k k j
  have kb := wk.1.2
  have kh := wk.2
  have hb := t.oh.2
  have y := ((move_iff _ _ _).mp x).2
  rw [grid_play o,t.slots] at y
  have wj : W j := by have := y.1;unfold fans at this;grind
  have jr := cost_pair o x
  have one (i : Sq) (ik : i≠k) : 1 ≤ charge w i := by
    simpa [ik] using Nat.le_trans (t.one i) (jr i)
  have two (i : Sq) (ui : U i) : 2 ≤ charge w i := by
    have ik : i≠k := fun v => gone (v ▸ ui)
    simpa [ik] using Nat.le_trans (t.two _ ui) (jr i)
  have live : ¬w.won true=true := by
    intro won
    obtain ⟨l,hl,pay⟩ := won_budget won 0
    apply noLine.pair k h l hl
    intro i hi
    by_cases ik : i=k
    · exact .inl ik
    have := one _ ik
    have := pay _ hi
    unfold nilV at *;omega
  have reply := no_force_first (n:=4+size U) (win.weaken (by omega)) live
  have mesh : grid w=erase (erase (fans h b W U W) h k) k j := by
    rw [show w=pairPlay u h k k j from rfl,pairPlay,grid_play x,grid_play o,t.slots]
  have act : w.active=aim (grid w) j := next_active _ _ _ _
  rw [act,mesh] at reply
  have g : Rack h b W U := ⟨t.sub,Ne.symm hb,by simp [W,ordinary,Kernel.outer,others],
    by simp [W,ordinary,Kernel.outer],num_outer ⟨Ne.symm t.b4,Ne.symm t.oh.1,Ne.symm hb⟩⟩
  obtain ⟨v,⟨l,hl,pay⟩,cap⟩ := g.doubleLock wk gone wj (n:=4+size U) (by omega) _ reply
  change ∀ i, touches l i → charge w i ≤ v i ∧ v i ≤ 4 + size U at pay
  have only : ∀ i, touches l i → trio h k j i := by
    intro i hi
    by_cases ih : i=h
    · exact .inl ih
    by_cases ik : i=k
    · exact .inr (.inl ik)
    by_cases ij : i=j
    · exact .inr (.inr ij)
    obtain ⟨once,zero⟩ := cap i ih ij
    have := (pay _ hi).1
    by_cases ui : U i
    · have := two _ ui;omega
    have := one _ ik;have := zero ui;omega
  by_cases jd : j=d
  · subst j
    exact (noLine.three safe l hl only).elim
  have z : grid u k h := by
    rw [t.slots];exact .inr (.inr (.inl ⟨rfl,wk⟩))
  have price : 1 ≤ charge w k := by
    apply notTaken (Nat.le_trans (t.one k) (by simpa using cost_step o false k)) x
    apply (noLine.three (plainDiff _ _ _ sum jd)).sub
    intro i mark
    rw [cells_after x,untouched _ _ kh] at mark
    have no := (grid_iff _ _ _).mp z
    have old := t.marks k i
    unfold trio at old ⊢
    split at mark <;> grind
  apply False.elim
  apply noLine.pair h j l hl
  intro i hi
  rcases only i hi with ih|ik|ij
  · exact .inl ih
  · subst i
    by_cases kj : k=j
    · exact .inr kj
    have := (pay _ hi).1
    have := (cap _ kh kj).2 gone
    omega
  exact .inr ij


theorem Carried.remove (t : Carried u b h U (ordinary b h)) (wk : ordinary b h k)
    (gone : ¬U k) (sum : b.val+d.val=8) (safe : ¬through h k d)
    (time : n≤4+size U) (win : Force (2*(n+1)) false u) :
    let w := pairPlay u h k k h
    Carried w b h U (without (ordinary b h) k) ∧ Force (2*n) false w ∧
    ∀ i, digit (w.atF h) i=(if i=k then 2 else digit (u.atF h) i) := by
  have kh := wk.2
  have kb := wk.1.2
  have slot : grid u h k := by rw [t.slots];exact .inr (.inl ⟨rfl,wk⟩)
  have o := (move_iff _ _ _).mpr ⟨.inr (t.act.trans (aim_open slot)),slot⟩
  have back : grid (u.play false (h,k)) k h := by
    rw [grid_play o,t.slots]
    exact ⟨.inr (.inr (.inl ⟨rfl,wk⟩)),by grind⟩
  let Z : Sites := fun _ => False
  have nl : noLine (plus Z h) := (noLine.pair h k).sub (by unfold plus Z pair;grind)
  have dry : Dry u h b Z Z := ⟨t.marks,t.flat,t.one,fun _ _ _ z => z.elim,.inl nl⟩
  have send := dry.send o
  obtain ⟨i,j,x,high⟩ := night o win (no_x_win t.one) (no_x_win send.one)
  have active := (next_active u false h k).trans (aim_open back)
  have ik : i=k := by have := ((move_iff _ _ _).mp x).1;unfold allows at this;grind
  subst i
  have jh := Carried.off t.toLend wk gone sum safe o x (high.weaken (by omega))
  subst j
  have hit := send.hit (T:=Z) x (.inl rfl) (.inl nl) (fun _ _ _ z => z.elim)
  have sub : ∀ i, U i → without (ordinary b h) k i :=
    fun i ui => ⟨t.sub i ui,fun eq => gone (eq ▸ ui)⟩
  refine ⟨⟨⟨t.b4,t.oh,sub,fun _ y => y.1,?_,next_active _ _ _ _,hit.marks,hit.one,
    ?_⟩,t.flat,?_⟩,high,?_⟩
  · rw [pairPlay,grid_play x,grid_play o,t.slots]
    apply grid_eq
    have hb := t.oh.2
    have uh : ¬U h := fun v => (t.sub _ v).2 rfl
    unfold erase fans without ordinary Kernel.outer others
    grind
  · intro i ui
    simpa [(sub _ ui).2] using Nat.le_trans (t.two i ui) (cost_pair o x i)
  · intro safeB
    simpa [Ne.symm kb] using Nat.le_trans (t.stay safeB) (cost_pair o x b)
  intro i
  rw [pairPlay,untouched _ _ (Ne.symm kh),cells_after o]
  simp [color,eq_comm]

#print axioms Carried.remove

end Three
end
end UT3.Kernel
