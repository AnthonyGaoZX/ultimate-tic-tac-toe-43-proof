import UT3.Kernel.ThreeHold

/-! The free loop hh, followed by O hb. If X leaves b for any j other than h, O can confine every possible new field win to j and h. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Three
open Guard Late

variable {a b c d f g h i j k p q r t x y z : Sq} {m n l : Nat} {Z U W S T R V L : Sites}
    {v : Profile} {e w : Grid} {B : Goal} {u : Board} {z' : Tile} {o : Option Sq} {turn : Bool}


structure Rack (h b : Sq) (W U : Sites) : Prop where
  sub : ∀ i, U i → W i
  bh : b≠h
  nb : ¬W b
  nh : ¬W h
  six : size W=6

def postJJ (h b j : Sq) (W U R D : Sites) :=
  clip (erase (fans h b W (without U j) R) j j) j D

theorem Rack.final (g : Rack h b W U) (uj : U j) (D : Sites) (subR : ∀ i, R i → W i)
    (time : n - size (postJJ h b j W U R D h) ≤ size (fun i => without U j i ∧ ¬D i)) :
    let F := postJJ h b j W U R D
    Defend n (edge F b h) (aim (edge F b h) b) (StrictTrim h U) := by
  let F := postJJ h b j W U R D
  let T : Sites := fun i => without U j i ∧ ¬D i
  have wj := g.sub j uj
  have six := g.six
  have bh := g.bh
  have nb := g.nb
  have nh := g.nh
  have uh : ¬U h := fun v => nh (g.sub _ v)
  have jh : j≠h := by grind
  have jb : j≠b := by grind
  have charge : n - size (F h) ≤ size T := time
  have sub (i : Sq) (ti : T i) : W i := g.sub _ ti.1.1
  have direct (i : Sq) (vi : plus W b i) (k : Sq) (tk : T k) :
      strip F h i k := by
    have wk := sub _ tk
    unfold strip F postJJ clip erase fans without
    unfold T without at tk
    unfold plus at vi
    grind
  have good (i : Sq) (vi : plus W b i) : n-size (F h) ≤ supply (strip F h) T i :=
    Nat.le_trans charge (size_mono fun k tk => ⟨direct i vi k tk,tk⟩)
  have amp : Ample (n-size (F h)) (strip F h) T (fun _ => False) := by
    refine ⟨charge,?_,?_⟩
    · intro p tp
      have wp := sub p tp
      have d1 := drop_eq wp
      have d2 := drop_le (without W p) j
      obtain ⟨q,⟨wq,qp⟩,qj⟩ := pick (S:=without (without W p) j)
        (by unfold without at *;omega)
      refine ⟨direct _ (.inl wp) _ tp,q,qp,?_⟩
      unfold strip F postJJ clip erase fans
      unfold T without at tp
      grind
    intro i
    by_cases vi : plus W b i
    · exact .inl (good _ vi)
    right
    intro k y
    obtain ⟨slot,no,_⟩ := y
    unfold F postJJ clip erase fans without at slot
    unfold plus at vi
    have ri : ¬R i := fun v => vi (.inl (subR _ v))
    have ui : ¬U i := fun v => vi (.inl (g.sub _ v))
    grind
  have rb : ¬R b := fun v => nb (subR _ v)
  have rh : ¬R h := fun v => nh (subR _ v)
  have hh : ¬F h h := by unfold F postJJ clip erase fans;grind
  have sym : ∀ i, F h i ↔ F i h := by unfold F postJJ clip erase fans;grind
  have core (i : Sq) (hi : F h i) : plus W b i := by
    unfold F postJJ clip erase fans at hi
    have sr := subR
    unfold plus;grind
  have nhT : ¬T h := fun t => nh (sub h t)
  have missing : ¬F b h := by unfold F postJJ clip erase fans without;grind
  dsimp only
  intro B reply
  by_cases pos : 0 < size (F h)
  case neg =>
    have empty : emptyRow F h := fun i x => pos (size_pos x)
    have eq : strip F h = F := by
      apply grid_eq
      intro i k
      have a : ¬F h k := empty k
      have b : ¬F i h := fun v => empty i ((sym i).mpr v)
      unfold strip;grind
    have shut : emptyRow (edge F b h) h := by
      intro i r;exact empty _ (r.resolve_right (by grind))
    rw [eq,size_zero empty,Nat.sub_zero] at amp
    have quota := good b (.inr rfl)
    rw [eq,size_zero empty,Nat.sub_zero] at quota
    obtain ⟨v,hv,cap⟩ := (amp.edge quota).direct nhT shut reply
    exact ⟨v,hv,cap.mono (fun _ v => v.1.1)⟩
  obtain ⟨q,hq⟩ := pick pos
  have play := reply.here (r:=h) (.inr ⟨rfl,rfl⟩)
  rw [remove_edge missing,aim_open hq] at play
  obtain ⟨v,hv,cap⟩ := intercept (n:=n) hh sym pos
    (T:=T) (fun t => nh (sub h t)) (fun q hq => amp.edge (good _ (core q hq))) _ play
  exact ⟨v,hv,cap.mono (fun i a => a.1.1)⟩


def TwoOnly (h j : Sq) (U : Sites) (v : Profile) :=
  ∀ i, i≠h → i≠j → v i ≤ 1 ∧ (¬U i → v i = 0)

theorem Rack.expel (g : Rack h b W U) (uj : U j) (time : n ≤ size U + 5) :
    let e := erase (edge (fans h b W U W) b h) b j
    Defend n e (aim e j) (TwoOnly h j U) := by
  let e := erase (edge (fans h b W U W) b h) b j
  let F := erase (fans h b W (without U j) W) j j
  let G := edge F b h
  have wj := g.sub j uj
  have nb := g.nb
  have nh := g.nh
  have bh := g.bh
  have jb : j≠b := by grind
  have jh : j≠h := by grind
  have loop : e j j := by unfold e erase edge fans;grind
  have rev : erase e j j j b := by unfold e erase edge fans;grind
  have eq : erase e j j = edge G j b := by
    apply grid_eq
    unfold e G F erase edge fans without;grind
  have jj : ¬G j j := by unfold G F erase edge;grind
  have out : ¬G j b := by unfold G F erase edge fans without;grind
  have sym : ∀ i, G j i → G i j := by unfold G F erase edge fans;grind
  dsimp only
  intro B reply
  have play := reply.next loop ⟨b,rev⟩
  rw [eq] at play
  rcases leave jb jj out sym play with ⟨v,hv,only⟩|⟨D,sub,le,tail⟩
  · exact ⟨v,hv,fun i _ ij => by rw [only _ ij];simp⟩
  let H := postJJ h b j W U W D
  have same : clip G j D = edge H b h := by
    apply grid_eq
    unfold G F H postJJ clip edge;grind
  rw [same] at tail
  have posCount : 5 + bit (¬D h) ≤ size (H h) := by
    have lower : size (without W j) ≤ size (without (H h) j) := by
      apply size_mono
      unfold H postJJ clip erase fans without;grind
    have eq := size_decomp (H h) j
    have sy : H h j ↔ ¬D h := by unfold H postJJ clip erase fans;grind
    rw [propext sy] at eq
    have t := drop_eq wj
    have := g.six
    unfold without at lower
    omega
  have charge : n-(size D+1) - size (H h) ≤ size (fun i => without U j i ∧ ¬D i) := by
    have uh : ¬U h := fun v => nh (g.sub _ v)
    have parts := partition (without U j) D
    have cut : size (fun i => without U j i ∧ D i) ≤ size (without D h) := by
      apply size_mono
      unfold without;grind
    have removed := drop_eq uj
    have count := size_decomp D h
    unfold without at *
    by_cases dh : D h
    · rw [bit_true dh] at count
      omega
    rw [bit_true dh] at posCount
    omega
  obtain ⟨v,hv,cap⟩ := g.final uj D (fun _ v => v) charge _ tail
  refine ⟨inc j (size D+1) v,hv,?_⟩
  intro i ih ij
  rw [inc_other ij]
  exact cap i ih

theorem Rack.only (g : Rack h b W U) (slots : grid u = edge (fans h b W U W) b h)
    (act : u.active=some b) (two : ∀ i, i=b ∨ U i → 2 ≤ charge u i)
    (one : ∀ i, i≠h → 1 ≤ charge u i)
    (time : n ≤ size U+5) (leg : (i,j)∈u.moves) (win : Force (2*n) false (u.play true (i,j))) :
    i=b ∧ j=h := by
  obtain ⟨yes,space⟩ := (move_iff _ _ _).mp leg
  rw [act,allows_some] at yes
  subst i
  refine ⟨rfl,?_⟩
  apply Classical.byContradiction
  intro jh
  have uj : U j := by
    rw [slots] at space
    have nb := g.nb
    have bh := g.bh
    have ub : ¬U b := fun v => nb (g.sub _ v)
    unfold edge fans at space;grind
  have replies := chosen leg win
  rw [slots] at replies
  obtain ⟨v,⟨l,hl,paid⟩,only⟩ := g.expel uj time _ replies
  apply noLine.pair h j l hl
  intro k hk
  by_cases kh : k=h
  · exact .inl kh
  by_cases kj : k=j
  · exact .inr kj
  have lo := (paid _ hk).1
  obtain ⟨low,no⟩ := only _ kh kj
  have a := one k kh
  by_cases kb : k=b
  · have ub : ¬U k := fun t => g.nb (kb ▸ g.sub _ t)
    have := no ub
    have := two k (.inl kb)
    subst k
    rw [add_here] at lo
    omega
  rw [add_other kb] at lo
  by_cases uk : U k
  · have := two k (.inr uk)
    omega
  have := no uk
  omega

#print axioms Rack.only


end Three
end
end UT3.Kernel
