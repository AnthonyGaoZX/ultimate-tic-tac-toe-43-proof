import UT3.Kernel.Fence

/-! An extra detour suffices to avoid b entirely when at most four ordinary exits of b remain. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Three
open Guard Late

variable {a b c d f g h i j k p q r t x y z : Sq} {m n l : Nat} {Z U W S T R V L : Sites}
    {v : Profile} {e w : Grid} {B : Goal} {u : Board} {z' : Tile} {o : Option Sq} {turn : Bool}


open Shift Attack Prefix

def Few (h b : Sq) (S W : Sites) (v : Profile) := Cap h b S W v ∧ v b=0

theorem Few.stop : Few h b S W nilV := ⟨.stop,rfl⟩

theorem Few.safe (c : Few h b S W v) (sk : S k) (g : Layout h b W S) :
    Few h b S W (add k v) := by
  have bk : b≠k := fun y => g.nb (y.symm ▸ g.sub _ sk)
  exact ⟨c.1.safe sk g,by rw [add_other bk,c.2]⟩

theorem Few.hub (c : Alone h v) (bh : b≠h) : Few h b S W v := ⟨.atHub c bh,c _ bh⟩

theorem Few.lock (c : StrictTrim h W v) (g : Layout h b W S) : Few h b S W v := by
  have val := (c _ g.bh).2 g.nb
  refine ⟨⟨.inr val,?_⟩,val⟩
  exact fun i ih _ => ⟨(c i ih).1,fun no => (c i ih).2 (fun w => no (.inl w))⟩

def Quota (e : Grid) (h b : Sq) (W S : Sites) (n : Nat) := size (e h) ≤ n →
  Guard.Budget e b W S W (n-size (e h)) ∧ Store e h b W S (n-size (e h))

theorem pickSafe (g : Zone e h b W S W) (time : Quota e h b W S n)
    (push : ∀ k, e h k → S k → Secure n (erase e h k) (some k) (Few h b S W)) :
    Defend n e (aim e h) (Few h b S W) := by
  intro B play
  by_cases ok : ∃ k, e h k ∧ S k
  · obtain ⟨k,y,sk⟩ := ok
    have kh := g.toLayout.away (i:=k) (.inl (g.sub _ sk))
    exact push k y sk _ (play.next y ⟨k,g.loops k (g.sub _ sk),by grind⟩)
  have all : ∀ i, e h i → ¬S i := fun i hi si => ok ⟨i,hi,si⟩
  by_cases left : size (e h) ≤ n
  · obtain ⟨v,hv,c⟩ := fenced (n:=n) g.toWeb all (time left).1.toWide (time left).2 (by omega) _ play
    have nb : ¬S b := fun z => g.nb (g.sub _ z)
    have no : ¬remain e h S b := fun y => y.elim nb (fun r => g.nb (g.top _ r))
    have val := (c _ nb).2 no
    refine ⟨v,hv,⟨.inr val,?_⟩,val⟩
    intro i _ ni
    obtain ⟨one,z⟩ := c _ ni
    exact ⟨one,fun outside => z (fun w => w.elim ni (fun y => outside (.inl (g.top _ y))))⟩
  have count := g.toWeb.last all
  cases n with
  | zero => exact ⟨nilV,play.1 rfl,.stop⟩
  | succ n =>
    have none : n=0 := by omega
    subst n
    obtain ⟨i,ri,_⟩ := g.spare
    have wi := g.top _ ri
    have ih := g.toLayout.away (i:=i) (.inl wi)
    have next := play.next ri ⟨i,g.loops _ wi,by grind⟩
    rcases next.at with stop|⟨j,_,tail⟩
    · exact ⟨nilV,stop,.stop⟩
    have nb := g.nb
    refine ⟨_,tail.1 rfl,⟨.inl (by rw [add_other (Ne.symm ih)];rfl),?_⟩,?bb⟩
    case bb => rw [add_other (show b≠i by grind)];rfl
    intro p _ _
    have ti := g.narrow _ ri
    by_cases pi : p=i
    · subst p;simp [nilV,plus,ti]
    simp [nilV,add_other pi]

theorem keepOut (g : Zone e h b W S W) (time : Quota e h b W S n)
    (hk : e h k) (sk : S k) :
    Secure n (erase e h k) (some k) (Few h b S W) := by
  induction n generalizing e k with
  | zero => exact fun _ play => ⟨nilV,play,.stop⟩
  | succ n ih =>
    intro B play
    rcases play.at with stop|⟨j,x,reply⟩
    · exact ⟨nilV,stop,.stop⟩
    have kh := g.toLayout.away (i:=k) (.inl (g.sub _ sk))
    have count := g.toWeb.drop hk
    by_cases jh : j=h
    · subst j
      have new : Zone (both e h k) h b W S W := by
        refine ⟨g.toWeb.pair (Ne.symm kh),g.subT,fun i y => g.narrow i y.1.1,?_⟩
        obtain ⟨i,y,ns⟩ := g.spare
        exact ⟨i,⟨⟨y,by grind⟩,by grind⟩,ns⟩
      have limit : Quota (both e h k) h b W S n := by
        intro le
        rw [show n-size (both e h k h) = n+1-size (e h) by omega]
        exact ⟨g.pay (time (by omega)).1 k,(time (by omega)).2.keep g.toLayout k⟩
      obtain ⟨v,hv,c⟩ := pickSafe new limit (fun _ r s => ih new limit r s) _ reply
      exact ⟨_,hv,c.safe sk g.toLayout⟩
    by_cases jk : j=k
    · subst j
      by_cases left : size (e h) ≤ n+1
      · obtain ⟨v,hv,c⟩ := g.lockOn (n:=n) (T:=W) (fun _ z => z)
          (fun i hi => Nat.le_trans (Nat.le_add_left 2 _) ((time left).1.rich i (.inl hi)))
          (time left).1.enough sk hk (by omega) _ reply
        exact ⟨_,hv,(Few.lock c g.toLayout).safe sk g.toLayout⟩
      have back : erase (erase e h k) k k k h := ⟨⟨(g.sym _ _).mp hk,by grind⟩,by grind⟩
      let F := erase (erase (erase e h k) k k) k h
      have flip : ∀ q, F h q ↔ F q h := by
        intro q;have := g.sym h q
        unfold F erase;grind
      have hh : ¬ F h h := fun z => g.nh (g.top h z.1.1.1)
      have same : F h = both e h k h := by funext i;unfold F both erase;grind
      obtain ⟨v,hv,c⟩ := locked (n:=n) hh flip (by rw [same];omega) _ (reply.here back)
      exact ⟨_,hv,(Few.hub c g.bh).safe sk g.toLayout⟩
    have back : erase (erase e h k) k j j k :=
      ⟨⟨(g.sym _ _).mp x.1,by grind⟩,by grind⟩
    let F := both e k j
    have next := g.move sk j jk
    have same : F h = e h := by funext i; unfold F both erase;grind
    have limit : Quota F h b W S n := by
      intro le
      rw [same] at le ⊢
      have z := time (by omega)
      rw [show n+1-size (e h) = n-size (e h)+1 by omega] at z
      exact ⟨z.1.lose (Ne.symm jk),z.2.lose g.toLayout sk (Ne.symm jk)⟩
    have eq : erase (erase (erase e h k) k j) j k = erase F h k := by
      apply grid_eq
      unfold F both erase
      grind
    have after := reply.here back
    have live : erase F h k k k := ⟨next.loops _ (g.sub _ sk),by grind⟩
    rw [eq,aim_open live] at after
    obtain ⟨v,hv,c⟩ := ih next limit (by change F h k;rw [same];exact hk) sk _ after
    exact ⟨_,hv,c.safe sk g.toLayout⟩

#print axioms keepOut

end Three
end
end UT3.Kernel
