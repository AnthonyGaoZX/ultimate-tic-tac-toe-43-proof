import UT3.Kernel.ReserveTwo

/-! X has just chosen a loop whose label and the two previous labels are not collinear. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Three
open Guard Late

variable {a b c d f g h i j k p q r t x y z : Sq} {m n l : Nat} {Z U W S T R V L : Sites}
    {v : Profile} {e w : Grid} {B : Goal} {u : Board} {z' : Tile} {o : Option Sq} {turn : Bool}


structure Fresh (h b : Sq) (W T S U R : Sites) : Prop extends Net h b W S U R where
  subT : ∀ i, T i → W i
  offers : ∀ i, S i → T i
  links : ∀ i, U i → T i
  arms : ∀ i, R i → T i
  cold : ∀ i, rest2 T S i → U i ∧ R i
  extra : ∃ i, rest2 T S i

theorem Fresh.whole (g : Net h b W S U R)
    (cold : ∀ i, rest2 W S i → U i ∧ R i) : Fresh h b W W S U R :=
  ⟨g,fun _ a => a,g.sub,g.subU,g.subR,cold,pick (by rw [g.toLayout.two];decide)⟩

theorem Fresh.zone (g : Fresh h b W T S U R) :
    Zone (fans h b W U R) h b W S T := by
  refine ⟨g.toLayout.web g.subU g.subR,g.subT,?_,?_⟩
  · rw [g.toLayout.row g.subU g.subR]
    exact g.arms
  rw [g.toLayout.row g.subU g.subR]
  obtain ⟨p,r⟩ := g.extra
  exact ⟨p,(g.cold _ r).2,r.2⟩

theorem Fresh.many (g : Fresh h b W T S U R) : 1 ≤ size U := by
  obtain ⟨p,r⟩ := g.extra
  exact size_pos ((g.cold _ r).1)

theorem Fresh.reduceR (g : Fresh h b W T S U R) (sk : S k) :
    Fresh h b W T S U (without R k) := by
  refine ⟨⟨g.toLayout,g.subU,fun _ a => g.subR _ a.1⟩,g.subT,g.offers,g.links,
    fun _ a => g.arms _ a.1,?_,g.extra⟩
  intro i ri
  exact ⟨(g.cold i ri).1,(g.cold i ri).2,fun eq => ri.2 (eq.symm ▸ sk)⟩

theorem Fresh.reduceU (g : Fresh h b W T S U R) (sk : S k) :
    Fresh h b W T S (without U k) R := by
  refine ⟨⟨g.toLayout,fun _ a => g.subU _ a.1,g.subR⟩,g.subT,g.offers,
    fun _ a => g.links _ a.1,g.arms,?_,g.extra⟩
  intro i ri
  exact ⟨⟨(g.cold i ri).1,fun eq => ri.2 (eq.symm ▸ sk)⟩,(g.cold i ri).2⟩

theorem Fresh.available (g : Fresh h b W T S U R) (vi : plus W b i) :
    size U ≤ supply (fans h b W U R) T i := by
  apply size_mono
  intro j uj
  have wj := g.subU j uj
  exact ⟨by unfold plus at vi;unfold fans;grind,g.links _ uj⟩

theorem Net.much (g : Net h b W S U R) (vi : plus W b i) :
    size U ≤ supply (fans h b W U R) W i := by
  apply size_mono
  intro j uj
  have wj := g.subU j uj
  exact ⟨by unfold plus at vi;unfold fans;grind,wj⟩

theorem Net.plusOne (g : Net h b W S U R) (wi : W i) :
    size U + 1 ≤ supply (fans h b W U R) (plus W b) i := by
  by_cases ui : U i
  · have le := size_mono g.subU
    rw [show size U + 1 = size (plus U b) from
      (insert_eq (show ¬U b from fun t => g.nb (g.subU _ t))).symm]
    apply size_mono
    rintro j (uj|rfl)
    · have wj := g.subU j uj
      exact ⟨.inl ⟨wi,wj⟩,.inl wj⟩
    exact ⟨.inr (.inr (.inr (.inr ⟨rfl,ui⟩))),.inr rfl⟩
  have d := drop_eq wi
  have short : size U ≤ size (fun j => W j ∧ j≠i) :=
    size_mono (fun j v => ⟨g.subU _ v,by grind⟩)
  apply Nat.le_trans (show size U+1 ≤ size W by omega)
  exact size_mono fun j wj => ⟨.inl ⟨wi,wj⟩,.inl wj⟩

theorem Net.patch (g : Net h b W S U R) (sk : S k) (wj : W j) (kj : k≠j)
    (small : m+2 ≤ size U) : Guard.Budget (both (fans h b W U R) k j) b W S W m := by
  let F := fans h b W U R
  let e := both F k j
  have nb := g.nb
  have wk := g.sub _ sk
  have untouched (i : Sq) (ik : i≠k) (ij : i≠j) (vi : plus W b i) :
      size U ≤ supply e W i := by
    apply Nat.le_trans (g.much vi)
    apply size_mono
    unfold e both erase
    grind
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i hi
    apply Nat.le_trans small
    rcases hi with wi|eq
    · have t := g.plusOne wi
      have loss := oneLost (fans h b W U R) (plus W b) i kj
      omega
    subst i
    exact Nat.le_trans (untouched b (by grind) (by grind) (.inr rfl))
      (size_mono (fun _ h => ⟨h.1,.inl h.2⟩))
  · have d := drop_le (rest2 W S) j
    rw [g.toLayout.two] at d
    obtain ⟨p,hp,pj⟩ := pick (S:=without (rest2 W S) j) (by unfold without;omega)
    have pk : p≠k := fun eq => hp.2 (eq.symm ▸ sk)
    exact ⟨p,hp,Nat.le_trans small (untouched p pk pj (.inl hp.1))⟩
  intro i vi
  have t := g.much vi
  have := oneLost (fans h b W U R) W i kj
  omega


theorem Fresh.deflect (g : Fresh h b W T S U R) (sk : S k) (rk : R k) (wj : W j)
    (time : n+2 ≤ size R + size U) :
    let F := erase (erase (fans h b W U R) h k) k j
    Defend n F (aim F j) (Cap h b S T) := by
  have z := g.zone
  have wk := g.sub _ sk
  have kh := g.toLayout.away (i:=k) (.inl wk)
  have row := g.toLayout.row g.subU g.subR
  have y : fans h b W U R h k := by rw [row];exact rk
  have deg := congrArg size row
  by_cases kj : k=j
  · subst j
    have many := g.many
    apply z.doubled (m:=size U-1) _ _ sk y (by omega)
    · intro i hi
      exact Nat.le_trans (by omega) (g.toNet.plusOne (g.subT _ hi))
    intro i vi
    exact Nat.le_trans (by omega) (g.available vi)
  let F := fans h b W U R
  let e := both F k j
  have jh := g.toLayout.away (i:=j) (.inl wj)
  have new := z.move sk _ (Ne.symm kj)
  have same : e h = F h := by funext i; unfold e both erase;grind
  have eq : erase (erase (erase F h k) k j) j k = erase e h k := by
    apply grid_eq
    unfold e both erase
    grind
  have limit : Limit e h b W S T n := by
    intro le
    rw [same,show F h = R from row] at le ⊢
    refine ⟨(g.toNet.patch (m:=n-size R) sk wj kj (by omega)).toWide,?_⟩
    intro i vi
    have base := g.available vi
    have loss := oneLost (fans h b W U R) T i kj
    unfold e F;omega
  have keep : e h k := by rw [same];exact y
  have back : erase (erase F h k) k j j k := ⟨⟨.inl ⟨wj,wk⟩,by grind⟩,by grind⟩
  dsimp only
  intro B reply
  change Replies n (erase (erase F h k) k j) _ B at reply
  have play := reply.here back
  have openK : erase e h k k k := ⟨new.loops _ wk,by grind⟩
  rw [eq,aim_open openK] at play
  exact new.hold limit keep sk B play

theorem Fresh.pick (g : Fresh h b W T S U R) (time : n+1 ≤ size R + size U)
    (push : ∀ k, R k → S k →
      Chase h b S (plus T b) true n (erase (fans h b W U R) h k) (some k) → False)
    (run : Chase h b S (plus T b) false n (fans h b W U R) (aim (fans h b W U R) h)) :
    False := by
  by_cases good : ∃ k, R k ∧ S k
  · obtain ⟨k,rk,sk⟩ := good
    have wk := g.subR k rk
    have kh : k≠h := fun v => g.nh (v ▸ wk)
    exact push k rk sk (run.move (.inr (.inl ⟨rfl,rk⟩)) ⟨k,.inl ⟨wk,wk⟩,by grind⟩)
  have eq : plus T b = allowSet S R b := by
    have u := g.cold
    have v := g.offers
    have w := g.arms
    funext i
    unfold rest2 at u
    unfold plus allowSet
    grind
  rw [eq] at run
  exact g.toNet.finish (by grind) time run



theorem Fresh.hold (g : Fresh h b W T S U R) (time : n+1 ≤ size R + size U) (rk : R k) (sk : S k)
    (run : Chase h b S (plus T b) true n (erase (fans h b W U R) h k) (some k)) : False := by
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
      exact new.pick tm (fun _ r s => ih new tm r s) nxt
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
      apply ih new _ rk sk newRun
      have := drop_eq uk
      unfold without;omega
    have wj : W j := by
      have := x.1
      unfold fans at this;grind
    apply mv.block kh (.inl sk)
    intro B reply
    obtain ⟨v,hv,cap⟩ := g.deflect (n:=n) sk rk wj time B reply
    exact ⟨v,hv,cap.safe sk g.toLayout⟩

theorem Fresh.resist (g : Fresh h b W T S U R) (time : n+1 ≤ size R + size U)
    (run : Chase h b S (plus T b) false n (fans h b W U R) (aim (fans h b W U R) h)) :
    False :=
  g.pick time (fun _ rk sk => g.hold time rk sk) run

#print axioms Fresh.resist


end Three
end
end UT3.Kernel
