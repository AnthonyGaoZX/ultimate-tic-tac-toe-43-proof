import UT3.Kernel.Slim

/-! Combine the two endgames for the case where the cost of b may have fallen to one. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Three
open Guard Late

variable {a b c d f g h i j k p q r t x y z : Sq} {m n l : Nat} {Z U W S T R V L : Sites}
    {v : Profile} {e w : Grid} {B : Goal} {u : Board} {z' : Tile} {o : Option Sq} {turn : Bool}


open Prefix Shift Attack

theorem Few.stopAt (c : Few h b S W v) : Stop h b S W v := by
  refine ⟨.inr c.2,?_⟩
  intro i ih ns
  obtain ⟨one,no⟩ := c.1.2 _ ih ns
  refine ⟨one,?_⟩
  intro nw
  by_cases ib : i=b
  · subst i;exact c.2
  exact no (fun v => v.elim nw ib)

theorem stock (g : Fresh h b W W S U R) (small : size U≤4)
    (sk : S k) (wj : W j) (kj : k≠j) (few : m+2≤size U) :
    Store (both (fans h b W U R) k j) h b W S m := by
  let F := fans h b W U R
  have nb := g.nb
  have wk := g.sub _ sk
  have kb : k≠b := by grind
  have jb : j≠b := by grind
  refine ⟨?_,?_,?_⟩
  · intro i wi
    have base : size S ≤ supply F S i := size_mono fun a sa => ⟨.inl ⟨wi,g.sub _ sa⟩,sa⟩
    have cut := oneLost F S i kj
    have := g.four
    change m+1≤supply (both F k j) S i;omega
  · have div := partition U S
    have less : size (fun i => U i ∧ ¬S i) ≤ size (rest2 W S) :=
      size_mono fun i a => ⟨g.subU i a.1,a.2⟩
    have := g.toLayout.two
    apply Nat.le_trans (show m≤size (fun i => U i ∧ S i) by omega)
    exact size_mono fun i t => ⟨⟨⟨.inr (.inr (.inr (.inl ⟨rfl,t.1⟩))),by grind⟩,by grind⟩,t.2⟩
  intro i t
  exact ⟨⟨.inr (.inr (.inr (.inl ⟨rfl,(g.cold _ t).1⟩))),by grind⟩,by grind⟩

theorem Fresh.deflectSlim (g : Fresh h b W W S U R) (small : size U≤4) (sk : S k) (rk : R k) (wj : W j)
    (time : n+2 ≤ size R + size U) :
    let F := erase (erase (fans h b W U R) h k) k j
    Defend n F (aim F j) (Few h b S W) := by
  have z := g.zone
  have wk := g.sub _ sk
  have kh := g.toLayout.away (i:=k) (.inl wk)
  have row := g.toLayout.row g.subU g.subR
  have y : fans h b W U R h k := by rw [row];exact rk
  have deg := congrArg size row
  by_cases kj : k=j
  · subst j
    have many := g.many
    dsimp only
    intro B run
    obtain ⟨v,hv,c⟩ := z.lockOn (T:=W) (m:=size U-1) (fun _ a => a)
      (fun i hi => Nat.le_trans (by omega) (g.toNet.plusOne hi))
      (fun i vi => Nat.le_trans (by omega) (g.toNet.much vi)) sk y (by omega : n+1 ≤ size (fans h b W U R h)+(size U-1))
      B run
    exact ⟨v,hv,.lock c g.toLayout⟩
  let F := fans h b W U R
  let e := both F k j
  have jh := g.toLayout.away (i:=j) (.inl wj)
  have new := z.move sk _ (Ne.symm kj)
  have same : e h = F h := by funext i; unfold e both erase;grind
  have eq : erase (erase (erase F h k) k j) j k = erase e h k := by
    apply grid_eq
    unfold e both erase
    grind
  have limit : Quota e h b W S n := by
    intro le
    rw [same,show F h = R from row] at le ⊢
    exact ⟨g.toNet.patch sk wj kj (by omega),stock g small sk wj kj (by omega)⟩
  have keep : e h k := by rw [same];exact y
  have back : erase (erase F h k) k j j k := ⟨⟨.inl ⟨wj,wk⟩,by grind⟩,by grind⟩
  dsimp only
  intro B reply
  change Replies n (erase (erase F h k) k j) _ B at reply
  have play := reply.here back
  have openK : erase e h k k k := ⟨new.loops _ wk,by grind⟩
  rw [eq,aim_open openK] at play
  exact keepOut new limit keep sk B play

theorem Fresh.pickSlim (g : Fresh h b W W S U R) (small : size U≤4) (time : n+1 ≤ size R + size U)
    (push : ∀ k, R k → S k →
      Chase h b S W true n (erase (fans h b W U R) h k) (some k) → False)
    (run : Chase h b S W false n (fans h b W U R) (aim (fans h b W U R) h)) :
    False := by
  by_cases good : ∃ k, R k ∧ S k
  · obtain ⟨k,rk,sk⟩ := good
    have wk := g.subR k rk
    have kh : k≠h := fun v => g.nh (v ▸ wk)
    exact push k rk sk (run.move (.inr (.inl ⟨rfl,rk⟩)) ⟨k,.inl ⟨wk,wk⟩,by grind⟩)
  have eq : W = rem S R := by
    have u := g.cold
    have v := g.sub
    have w := g.subR
    funext i
    unfold rest2 at u
    unfold rem
    grind
  apply g.toNet.endSlim (by grind) small time
  rw [←eq];exact run



theorem Fresh.holdSlim (g : Fresh h b W W S U R) (small : size U≤4) (time : n+1 ≤ size R + size U) (rk : R k) (sk : S k)
    (run : Chase h b S W true n (erase (fans h b W U R) h k) (some k)) : False := by
  induction n generalizing U R k with
  | zero => exact run.zero
  | succ n ih =>
    have wk := g.subR k rk
    have nh := g.nh
    have bh := g.bh
    have nb := g.nb
    have kh : k≠h := by grind
    have kb : k≠b := by grind
    have uh : ¬U h := fun t => nh (g.subU _ t)
    have rb : ¬R b := fun t => nb (g.subR _ t)
    obtain ⟨j,x,mv⟩ := run.at
    by_cases jh : j=h
    · subst j
      have nxt := mv.safe (.inl rfl) sk kh kb
      have eq : erase (erase (fans h b W U R) h k) k h = fans h b W U (without R k) := by
        apply grid_eq
        unfold erase fans without;grind
      rw [eq] at nxt
      have new := g.reduceR sk
      have tm : n+1 ≤ size (without R k) + size U := by
        have := drop_eq rk
        unfold without;omega
      exact new.pickSlim small tm (fun _ r s => ih new small tm r s) nxt
    by_cases jb : j=b
    · subst j
      have uk : U k := by
        have := x.1
        unfold fans at this;grind
      have nxt := mv.safe (.inr rfl) sk kh kb
      have y : erase (erase (fans h b W U R) h k) k b b k :=
        ⟨⟨.inr (.inr (.inr (.inl ⟨rfl,uk⟩))),by grind⟩,by grind⟩
      have newRun := nxt.move y ⟨k,⟨⟨.inl ⟨wk,wk⟩,by grind⟩,by grind⟩,by grind⟩
      have eq : erase (erase (erase (fans h b W U R) h k) k b) b k =
          erase (fans h b W (without U k) R) h k := by
        apply grid_eq
        unfold erase fans without;grind
      rw [eq] at newRun
      have new := g.reduceU sk
      apply ih new _ _ rk sk newRun
      · have := drop_eq uk;unfold without;omega
      have := drop_eq uk
      unfold without;omega
    have wj : W j := by
      have := x.1
      unfold fans at this;grind
    apply mv.block kh (.inl sk)
    intro B reply
    obtain ⟨v,hv,cap⟩ := g.deflectSlim (n:=n) small sk rk wj time B reply
    exact ⟨v,hv,(cap.safe sk g.toLayout).stopAt⟩

theorem Fresh.resistSlim (g : Fresh h b W W S U R) (small : size U≤4) (time : n+1 ≤ size R + size U)
    (run : Chase h b S W false n (fans h b W U R) (aim (fans h b W U R) h)) :
    False :=
  g.pickSlim small time (fun _ rk sk => g.holdSlim small time rk sk) run


#print axioms Fresh.resistSlim


theorem Returned.light (t : Returned u b h U) (g : Selection b h U S) (small : size U≤4)
    (flat : ¬through 4 b h) : ¬Force (2*(5+size U)) false u := by
  let W := ordinary b h
  have f : Fresh h b W W S U W :=
    Fresh.whole ⟨g.toLayout,t.sub,fun _ a => a⟩ (fun _ a => ⟨g.spread _ a.1 a.2,a.1⟩)
  have dry : Dry u h b S W :=
    ⟨t.marks,noLine.three flat,t.one,fun i _ ns wi => .inl (t.two i (g.spread _ wi ns)),.inl g.safe⟩
  intro win
  apply f.resistSlim small (n:=5+size U) (by unfold W;rw [g.six];omega)
  exact ⟨u,.inl dry,by omega,t.slots,t.act.trans (by rw [t.slots]),win.weaken (by simp)⟩

#print axioms Returned.light


end Three
end
end UT3.Kernel
