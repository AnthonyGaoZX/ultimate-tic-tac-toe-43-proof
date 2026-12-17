import UT3.Kernel.Shutter

/-! In the exchange with four offers, schedule the one that could create a line with h after all of the other three. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Three
open Guard Late

variable {a b c d f g h i j k p q r t x y z : Sq} {m n l : Nat} {Z U W S T R V L : Sites}
    {v : Profile} {e w : Grid} {B : Goal} {u : Board} {z' : Tile} {o : Option Sq} {turn : Bool}


structure Watch (u : Board) (h b : Sq) (W T S : Sites) (p : Sq) : Prop
    extends Monitor u h b W T S p where
  side : (noLine (trio 4 b h) ∧ Marks u b h ∧ ∀ i, 1 ≤ charge u i) ∨
    (Pressure u h b S ∧ 2 ≤ charge u b)

theorem Watch.hit (g : Watch u h b W T S p) (leg : (i,j)∈u.moves)
    (ok : j=h ∨ j=b) (sk : without S p i) :
    Watch (u.play true (i,j)) h b W T S p := by
  refine ⟨g.toMonitor.step leg (fun _ => sk),?_⟩
  rcases g.side with ⟨flat,marks,live⟩|⟨pressure,two⟩
  · have dry : Dry u h b (without S p) (fun _ => False) :=
      ⟨marks,flat,live,fun _ _ _ x => x.elim,.inl g.early⟩
    have new := dry.hit (T:=fun _ => False) leg ok (.inl g.early) (fun _ _ _ x => x.elim)
    exact .inl ⟨flat,new.marks,new.one⟩
  have ih : i≠h := fun z => pressure.noH (z ▸ sk.1)
  have ib : i≠b := fun z => pressure.noB (z ▸ sk.1)
  exact .inr ⟨pressure.step (fun i ns => g.one i (fun x => ns x.1)) leg (by grind),
    by simpa [Ne.symm ib] using Nat.le_trans two (cost_step leg true b)⟩

theorem Watch.send (g : Watch u h b W T S p) (leg : (i,j)∈u.moves) :
    Watch (u.play false (i,j)) h b W T S p := by
  refine ⟨g.toMonitor.step leg (by simp),?_⟩
  rcases g.side with ⟨flat,marks,live⟩|⟨pressure,two⟩
  · exact .inl ⟨flat,marks.step leg (by simp),
      fun r => Nat.le_trans (live r) (by simpa using cost_step leg false r)⟩
  exact .inr ⟨pressure.step (fun i ns => g.one i (fun x => ns x.1)) leg (by simp),
    Nat.le_trans two (by simpa using cost_step leg false b)⟩

theorem Watch.finale (g : Watch u h b W T S p) (cost : 32 ≤ charge u h) :
    Poised u h b S (plus T b) := by
  rcases g.side with ⟨flat,marks,live⟩|⟨pressure,two⟩
  · exact .inl ⟨marks,flat,live,fun i _ ns vi => g.two i ns vi,.inr ⟨g.later,cost⟩⟩
  refine .inr ⟨pressure,fun i ns => g.one i (fun x => ns x.1),?_,.inr ⟨g.later,cost⟩⟩
  intro i _ ns vi
  exact (g.two i ns vi).elim id (fun z => z.1.symm ▸ two)

/-- Only the two exits h and b have been used since the exchange began.
The p-exit of b is already spent, whereas the p-exit of h is reserved. -/
structure Screen (h b : Sq) (W T S U R : Sites) (p : Sq) : Prop extends Fresh h b W T S U R where
  gone : ¬U p
  still : R p

theorem Screen.cover (s : Screen h b W T S U R p) (vi : plus W b i) :
    size U ≤ supply (fans h b W U R) (without T p) i := by
  apply size_mono
  intro j uj
  have wj := s.subU _ uj
  have jp : j≠p := fun e => s.gone (e ▸ uj)
  refine ⟨?_,s.links _ uj,jp⟩
  unfold plus at vi;unfold fans;grind

theorem Screen.pick (s : Screen h b W T S U R p) (g : Watch u h b W T S p)
    (time : n+1 ≤ size R + size U) (slots : grid u=fans h b W U R)
    (act : u.active=aim (fans h b W U R) h) (high : Force (2*n+1) false u)
    (push : ∀ k, R k → without S p k →
      let w := u.play false (h,k)
      Watch w h b W T S p → GuardTurn w h b W T S p n (fans h b W U R) k → False) : False := by
  let F := fans h b W U R
  have row := s.toLayout.row s.subU s.subR
  have z := s.toFresh.zone
  by_cases active : ∃ k, R k ∧ without S p k
  · obtain ⟨k,rk,sk⟩ := active
    have openK : F h k := by rw [show F h=R from row];exact rk
    have leg : (h,k)∈u.moves := (move_iff _ _ _).mpr
      ⟨.inr (act.trans (aim_open openK)),by rw [slots];exact openK⟩
    exact push k rk sk (g.send leg) (g.toMonitor.offer slots act high openK sk.1
      (z.loops _ (s.subR _ rk)))
  have rp : F h p := by rw [show F h=R from row];exact s.still
  have leg : (h,p)∈u.moves := (move_iff _ _ _).mpr
    ⟨.inr (act.trans (aim_open rp)),by rw [slots];exact rp⟩
  obtain ⟨⟨m,net,now,win⟩,dead⟩ := g.toMonitor.sendLast slots act high rp
    (z.loops _ (s.subR _ s.still)) (by rw [row];grind)
  have tiny : n<32 := by have := size_bound R;have := size_bound U;omega
  apply s.toFresh.hold time s.still g.sp
  exact ⟨_,(g.send leg).finale dead,tiny,net,now,by simpa using win⟩

theorem Screen.detour (s : Screen h b W T S U R p)
    (run : GuardTurn u h b W T S p (n+1) (fans h b W U R) k) (rk : R k) (sk : without S p k)
    (time : n+2 ≤ size R + size U) (leg : (k,j)∈u.moves)
    (x : erase (fans h b W U R) h k k j) (win : Force (2*n+1) false (u.play true (k,j)))
    (wj : W j) : False := by
  let F := fans h b W U R
  have z := s.toFresh.zone
  have row : F h=R := s.toLayout.row s.subU s.subR
  have hk : F h k := by rw [row];exact rk
  have hp : F h p := by rw [row];exact s.still
  by_cases jk : j=k
  · subst j
    have many := s.toFresh.many
    apply run.doubled (m:=size U-1) z hk sk _ _ _ leg win
    · change n+1 ≤ size (F h) + (size U-1)
      rw [row];omega
    · intro i hi
      exact Nat.le_trans (by omega) (s.toNet.plusOne (s.subT _ hi.1))
    intro i vi
    exact Nat.le_trans (by omega) (s.cover vi)
  have jh := s.toLayout.away (i:=j) (.inl wj)
  have kh := s.toLayout.away (i:=k) (.inl (s.subR k rk))
  have new := z.move sk.1 _ jk
  have same : both F k j h = F h := by funext i;unfold both erase;grind
  have limit : Limit (both F k j) h b W S (without T p) n := by
    intro le
    rw [same,row] at le ⊢
    refine ⟨(s.toNet.patch (m:=n-size R) sk.1 wj (Ne.symm jk) (by omega)).toWide,?_⟩
    intro i vi
    have a := s.cover vi
    have l := oneLost (fans h b W U R) (without T p) i (Ne.symm jk)
    unfold F;omega
  have tiny : n<32 := by have := size_bound R;have := size_bound U;omega
  exact (run.back z sk leg x win jk jh).block new (by rw [same];exact hk)
    sk (by rw [same];exact hp) tiny limit


theorem Screen.hold (s : Screen h b W T S U R p) (g : Watch u h b W T S p)
    (run : GuardTurn u h b W T S p n (fans h b W U R) k)
    (rk : R k) (sk : without S p k) (time : n+1 ≤ size R + size U) : False := by
  induction n generalizing u k U R with
  | zero => exact run.1.live run.2.2.2
  | succ n ih =>
    obtain ⟨j,leg,x,_,win⟩ := run.take sk
    have wk := s.subR _ rk
    have bh := s.bh
    have nb := s.nb
    have nh := s.nh
    have kh : k≠h := by grind
    have kb : k≠b := by grind
    have pk := Ne.symm sk.2
    have uh : ¬U h := fun v => nh (s.subU _ v)
    have rb : ¬R b := fun v => nb (s.subR _ v)
    by_cases jh : j=h
    · subst j
      have new : Screen h b W T S U (without R k) p :=
        ⟨s.toFresh.reduceR sk.1,s.gone,s.still,pk⟩
      have net : grid (u.play true (k,h)) = fans h b W U (without R k) := by
        rw [grid_play leg,run.2.1]
        apply grid_eq;unfold erase fans without;grind
      have tm : n+1≤size (without R k)+size U := by
        have := drop_eq rk;unfold without;omega
      apply new.pick (g.hit leg (.inl rfl) sk) tm net
        ((next_active _ _ _ _).trans (by rw [net])) win
      exact fun _ rk' sk' g' play => ih new g' play rk' sk' tm
    by_cases jb : j=b
    · subst j
      have uk : U k := by have := x.1;unfold fans at this;grind
      have y : (b,k)∈(u.play true (k,b)).moves := by
        have gridbk : grid (u.play true (k,b)) b k := by
          rw [grid_play leg,run.2.1]
          exact ⟨⟨.inr (.inr (.inr (.inl ⟨rfl,uk⟩))),by grind⟩,by grind⟩
        exact (move_iff _ _ _).mpr ⟨.inr ((next_active _ _ _ _).trans (aim_open gridbk)),gridbk⟩
      have play := run.back s.toFresh.zone sk leg x win (Ne.symm kb) bh
      have eq : both (fans h b W U R) k b = fans h b W (without U k) R := by
        apply grid_eq;unfold both erase fans without;grind
      rw [eq] at play
      have new : Screen h b W T S (without U k) R p :=
        ⟨s.toFresh.reduceU sk.1,fun v => s.gone v.1,s.still⟩
      apply ih new ((g.hit leg (.inr rfl) sk).send y) play rk sk
      have := drop_eq uk;unfold without;omega
    apply s.detour run rk sk time leg x win
    have := x.1
    unfold fans at this;grind

theorem Screen.guard (s : Screen h b W T S U R p) (g : Watch u h b W T S p)
    (time : n+1 ≤ size R + size U) (slots : grid u=fans h b W U R)
    (act : u.active=aim (fans h b W U R) h) : ¬Force (2*n) false u :=
  fun high => s.pick g time slots act (high.weaken (by omega))
    (fun _ rk sk g' play => s.hold g' play rk sk time)

#print axioms Screen.guard


end Three
end
end UT3.Kernel
