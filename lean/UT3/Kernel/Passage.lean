import UT3.Kernel.LastOffer

/-! The one remaining special exit is bd. If X detours from p to d, answer dd; upon dp answer pp. The two paired returns leave a choice of cold destinations. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Three
open Guard Late

variable {a b c d f g h i j k p q r t x y z : Sq} {m n l : Nat} {Z U W S T R V L : Sites}
    {v : Profile} {e w : Grid} {B : Goal} {u : Board} {z' : Tile} {o : Option Sq} {turn : Bool}


open Attack Shift

def extraPair (h b p : Sq) (W U R : Sites) : Grid :=
  edge (edge (fans h b W (without U p) R) b h) p b

theorem Rack.atP (g : Rack h b W U) (up : U p) (sub : ∀ i, R i → W i)
    (np : ¬R p) (time : n+1 ≤ size U+size R) :
    let G := extraPair h b p W U R
    Defend n G (aim G p) (TwoOnly h p U) := by
  let G := extraPair h b p W U R
  let F := erase (fans h b W (without U p) R) p p
  let E := edge F b h
  have bh := g.bh
  have nb := g.nb
  have nh := g.nh
  have wp := g.sub _ up
  have ph : p≠h := by grind
  have pb : p≠b := by grind
  have uh : ¬U h := fun t => nh (g.sub _ t)
  have rb : ¬R b := fun t => nb (sub _ t)
  have rh : ¬R h := fun t => nh (sub _ t)
  have pp : G p p := .inl (.inl (.inl ⟨wp,wp⟩))
  have link : erase G p p p b := ⟨.inr ⟨rfl,rfl⟩,by grind⟩
  have eq : erase G p p = edge E p b := by
    apply grid_eq
    unfold G E F extraPair edge erase;grind
  have used : ¬E p p := by unfold E F edge erase;grind
  have gone : ¬E p b := by unfold E F edge erase fans without;grind
  have mirror : ∀ i, E p i → E i p := by unfold E F edge erase fans;grind
  dsimp only
  intro B reply
  have step := reply.next pp ⟨b,link⟩
  rw [eq] at step
  rcases leave pb used gone mirror step with ⟨v,hv,only⟩|⟨D,subD,cost,tail⟩
  · exact ⟨v,hv,fun i _ ip => by rw [only _ ip];simp⟩
  let H := postJJ h b p W U R D
  have same : clip E p D = edge H b h := by
    apply grid_eq
    unfold H postJJ E F clip edge;grind
  rw [same] at tail
  have keep : H h=R := by
    funext i
    unfold H postJJ clip erase fans without;grind
  have pay : n-(size D+1)-size (H h) ≤ size (fun i => without U p i ∧ ¬D i) := by
    rw [keep]
    have a := partition (without U p) D
    have c := drop_eq up
    have re : size (fun i => without U p i ∧ D i) ≤ size D := size_mono fun _ v => v.2
    unfold without at *
    omega
  obtain ⟨v,hv,cap⟩ := g.final up D sub pay _ tail
  refine ⟨inc p (size D+1) v,hv,?_⟩
  intro i ih ip
  rw [inc_other ip]
  exact cap _ ih

theorem Rack.atH (g : Rack h b W U) (up : U p) (time : n ≤ size U+5) :
    let G := extraPair h b p W U (without W p)
    Secure n (edge G h p) (some h) (TwoOnly h p U) := by
  let G := extraPair h b p W U (without W p)
  have bh := g.bh
  have nb := g.nb
  have nh := g.nh
  have wp := g.sub _ up
  have ph : p≠h := by grind
  have pb : p≠b := by grind
  have uh : ¬U h := fun t => nh (g.sub _ t)
  have used : ¬G h h := by unfold G extraPair edge fans without;grind
  have gone : ¬G h p := by unfold G extraPair edge fans without;grind
  have mirror : ∀ i, G h i → G i h := by unfold G extraPair edge fans;grind
  dsimp only
  intro B play
  rcases leave (Ne.symm ph) used gone mirror play with ⟨v,hv,only⟩|⟨D,subD,cost,tail⟩
  · exact ⟨v,hv,fun i ih _ => by rw [only _ ih];simp⟩
  let R := fun i => without W p i ∧ ¬D i
  have sub : ∀ i, R i → W i := fun _ v => v.1.1
  have eq : clip G h D = extraPair h b p W U R := by
    have db : ¬D b := by
      have no : ¬G h b := by unfold G extraPair edge fans without;grind
      exact fun t => no (subD _ t)
    apply grid_eq
    unfold G R extraPair clip edge fans without;grind
  rw [eq] at tail
  have many : n-(size D+1)+1 ≤ size U+size R := by
    have a := partition (without W p) D
    have c := drop_eq wp
    have re : size (fun i => without W p i ∧ D i) ≤ size D := size_mono fun _ v => v.2
    have six := g.six
    unfold R
    unfold without at *
    omega
  obtain ⟨v,hv,cap⟩ := g.atP up sub (fun y => y.1.2 rfl) many _ tail
  refine ⟨inc h (size D+1) v,hv,?_⟩
  intro i ih ip
  rw [inc_other ih]
  exact cap _ ih ip


theorem Rack.toH (g : Rack h b W U) (up : U p) (time : n≤size U+5) :
    let e := erase (erase (edge (edge (fans h b W U W) h h) b h) b p) p h
    Defend n e (aim e h) (TwoOnly h p U) := by
  have bh := g.bh
  have nb := g.nb
  have nh := g.nh
  have wp := g.sub _ up
  have ph : p≠h := by grind
  have pb : p≠b := by grind
  have uh : ¬U h := fun t => nh (g.sub _ t)
  let e := erase (erase (edge (edge (fans h b W U W) h h) b h) b p) p h
  have loop : e h h := by unfold e erase edge;grind
  have rev : erase e h h h p := by unfold e erase edge fans;grind
  have eq : erase e h h = edge (extraPair h b p W U (without W p)) h p := by
    apply grid_eq
    unfold e erase extraPair edge fans without;grind
  dsimp only
  intro B reply
  have play := reply.next loop ⟨p,rev⟩
  rw [eq] at play
  exact g.atH up time B play

theorem apart (op : Opposite b d) (wj : ordinary b d j) :
    ¬through b j d := by
  have old : through b d 4 := by
    obtain ⟨l,hl,pts⟩ := op.2.1
    have all := (touch_three l).mp pts
    have diff := line_diff l hl
    unfold trio at all
    unfold different at diff
    refine ⟨op.1.2.2,op.1.1,op.1.2.1,l,hl,?_,?_,?_⟩ <;> unfold touches <;> grind
  rintro ⟨bj,db,dj,l,hl,lb,lj,ld⟩
  have col : through b d j := ⟨op.1.2.2,bj.symm,dj.symm,l,hl,lb,ld,lj⟩
  exact wj.1.1 (small_iff.mp (one_third b d) _ _ col old)

theorem normal (t : Once u b d d U) (up : U p)
    (best : Best (u.play false (b,p)) (2*(5+size U)) (i,j)) : i=p ∧ j=b := by
  have wp := t.sub _ up
  have pb := wp.1.2
  have pd := wp.2
  have fb := t.op.1.1
  have fd := t.op.1.2.1
  have bd := t.op.1.2.2
  have y : grid u b p := by
    rw [t.slots]
    unfold beforeSecond edge fans;grind
  have o := (move_iff _ _ _).mpr ⟨.inr (t.act.trans (aim_open y)),y⟩
  obtain ⟨ok,slot⟩ := (move_iff _ _ _).mp best.1
  have pp : grid (u.play false (b,p)) p p := by
    rw [grid_play o,t.slots]
    unfold beforeSecond erase edge fans;grind
  rw [next_active,aim_open pp,allows_some] at ok
  subst i
  refine ⟨rfl,?_⟩
  apply Classical.byContradiction
  intro jb
  have replies := chosen best.1 best.2
  have tiny : 5+size U+1<32 := by have := size_bound U;omega
  by_cases jd : j=d
  · subst j
    let W := ordinary b d
    have r : Rack d b W U :=
      ⟨t.sub,bd,by simp [W,ordinary,outer,others],by simp [W,ordinary,outer],t.op.ordinary6⟩
    rw [grid_play o,t.slots] at replies
    obtain ⟨v,hv,cap⟩ := r.toH (n:=5+size U) up (by omega) _ replies
    apply t.refute (budget_back o hv) tiny
    apply (noLine.pair d p).sub
    intro k hk
    by_cases kd : k=d
    · exact .inl kd
    by_cases kp : k=p
    · exact .inr kp
    obtain ⟨once,zero⟩ := cap _ kd kp
    rw [add_other kp] at hk
    by_cases uk : U k <;> grind
  have nd : ¬U d := fun z => (t.sub _ z).2 rfl
  have net : grid u=edge (wheel 4 b U) b d := by
    rw [t.slots]
    apply grid_eq
    unfold beforeSecond edge fans wheel ordinary outer others;grind
  rw [grid_play o,net] at slot replies
  have oj : others 4 b j := by
    have q := slot.1
    unfold edge wheel at q;grind
  have diff : different 4 b j := ⟨fb,Ne.symm oj.1,Ne.symm jb⟩
  have dest : Suitable 4 b j d := .inr
    ⟨⟨⟨Ne.symm fd,Ne.symm bd⟩,Ne.symm jd⟩,apart t.op ⟨oj,jd⟩⟩
  obtain ⟨v,hv,quiet⟩ := other_exit diff (fun i z => (t.sub _ z).1) dest nd up
    (Nat.le_refl _) replies
  exact t.refute (budget_back o hv) tiny quiet

#print axioms normal


end Three
end
end UT3.Kernel
