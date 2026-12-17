import UT3.Kernel.ThinFinal

/-! In a few configurations, spend the h exit to a previously visited k first. If X then chooses j, lock j before returning to h. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Three
open Guard Late

variable {a b c d f g h i j k p q r t x y z : Sq} {m n l : Nat} {Z U W S T R V L : Sites}
    {v : Profile} {e w : Grid} {B : Goal} {u : Board} {z' : Tile} {o : Option Sq} {turn : Bool}


open Prefix Shift Attack

def kernelLinks (h b k j : Sq) (W U : Sites) :=
  erase (both (fans h b W U (without W k)) k j) j j

theorem Rack.leaveJ (g : Rack h b W U) (wk : W k) (gone : ¬U k)
    (wj : W j) (D : Sites) (time : n+size D≤size U+3+bit (j=k)) :
    let F := clip (kernelLinks h b k j W U) j D
    Defend n (edge F k h) (aim (edge F k h) k) (StrictTrim h U) := by
  let F := clip (kernelLinks h b k j W U) j D
  let T : Sites := fun i => without U j i ∧ ¬D i
  have six := g.six
  have bh := g.bh
  have nb := g.nb
  have nh := g.nh
  have uh : ¬U h := fun v => nh (g.sub _ v)
  have jh : j≠h := by grind
  have jb : j≠b := by grind
  have kh : k≠h := by grind
  have kb : k≠b := by grind
  have four : 4≤size (F h) := by
    have t := drop_eq wk
    have z := drop_le (without W k) j
    apply Nat.le_trans (show 4≤size (without (without W k) j) by unfold without at *;omega)
    apply size_mono
    intro i r
    unfold F clip kernelLinks both erase fans without
    unfold without at r;grind
  have charge : n - size (F h) ≤ size T := by
    have split := partition (without U j) D
    have few : size (fun i => without U j i ∧ D i) ≤ size D := size_mono fun _ v => v.2
    have count := drop_le U j
    by_cases eq : j=k
    · have same : without U j = U := by funext;unfold without;grind
      rw [same] at split few
      unfold T;rw [same]
      have := bit_le (j=k);omega
    rw [bit_false eq] at time
    unfold T without at *;omega
  have sub (i : Sq) (ti : T i) : W i := g.sub _ ti.1.1
  have direct (i : Sq) (vi : plus W b i) (a : Sq) (ta : T a) :
      strip F h i a := by
    have wa := sub _ ta
    unfold strip F clip kernelLinks both erase fans without
    unfold T without at ta
    unfold plus at vi;grind
  have good (i : Sq) (vi : plus W b i) : n-size (F h) ≤ supply (strip F h) T i :=
    Nat.le_trans charge (size_mono fun a ta => ⟨direct i vi a ta,ta⟩)
  have amp : Ample (n-size (F h)) (strip F h) T (fun _ => False) := by
    refine ⟨charge,?_,?_⟩
    · intro p tp
      have wp := sub p tp
      have d1 := drop_eq wp
      have d2 := drop_le (without W p) j
      obtain ⟨q,⟨wq,qp⟩,qj⟩ := pick (S:=without (without W p) j)
        (by unfold without at *;omega)
      refine ⟨direct _ (.inl wp) _ tp,q,qp,?_⟩
      unfold strip F clip kernelLinks both erase fans
      unfold T without at tp
      grind
    intro i
    by_cases vi : plus W b i
    · exact .inl (good _ vi)
    right
    intro a y
    obtain ⟨slot,no,_⟩ := y
    unfold F clip kernelLinks both erase fans without at slot
    unfold plus at vi
    have ui : ¬U i := fun v => vi (.inl (g.sub _ v))
    grind
  have hh : ¬F h h := by unfold F clip kernelLinks both erase fans without;grind
  have sym : ∀ i, F h i ↔ F i h := by unfold F clip kernelLinks both erase fans;grind
  have core (i : Sq) (hi : F h i) : plus W b i := by
    unfold F clip kernelLinks both erase fans without at hi
    unfold plus;grind
  have nhT : ¬T h := fun t => nh (sub h t)
  have missing : ¬F k h := by unfold F clip kernelLinks both erase fans without;grind
  dsimp only
  intro B reply
  have pos : 0 < size (F h) := by omega
  obtain ⟨q,hq⟩ := pick pos
  have play := reply.here (r:=h) (.inr ⟨rfl,rfl⟩)
  rw [remove_edge missing,aim_open hq] at play
  obtain ⟨v,hv,cap⟩ := intercept (n:=n) hh sym pos nhT
    (fun q hq => amp.edge (good _ (core q hq))) _ play
  exact ⟨v,hv,cap.mono (fun i a => a.1.1)⟩


theorem Rack.doubleLock (g : Rack h b W U) (wk : W k) (gone : ¬U k) (wj : W j)
    (time : n≤4+size U) :
    let F := erase (erase (fans h b W U W) h k) k j
    Defend n F (aim F j) (TwoOnly h j U) := by
  let F := erase (erase (fans h b W U W) h k) k j
  let E := edge (kernelLinks h b k j W U) k h
  have bh := g.bh
  have nh := g.nh
  have nb := g.nb
  have kh : k≠h := by grind
  have jh : j≠h := by grind
  have uh : ¬U h := fun v => nh (g.sub _ v)
  dsimp only
  intro B reply
  by_cases jk : j=k
  · subst j
    let D : Sites := fun _ => False
    have eq : erase (erase (fans h b W U W) h k) k k =
        edge (clip (kernelLinks h b k k W U) k D) k h := by
      apply grid_eq
      unfold D kernelLinks clip edge fans both erase without;grind
    rw [eq] at reply
    obtain ⟨v,hv,c⟩ := g.leaveJ wk gone wk D (n:=n)
      (by simp [D,size_none];omega) B reply
    exact ⟨v,hv,fun i ih _ => c _ ih⟩
  have jj : F j j := ⟨⟨.inl ⟨wj,wj⟩,by grind⟩,by grind⟩
  have back : erase F j j j k := ⟨⟨⟨.inl ⟨wj,wk⟩,by grind⟩,by grind⟩,by grind⟩
  have eq : erase F j j = edge E j k := by
    apply grid_eq
    unfold F E kernelLinks edge fans both erase without;grind
  have used : ¬E j j := by unfold E edge kernelLinks erase;grind
  have out : ¬E j k := by unfold E edge kernelLinks both erase;grind
  have mirror : ∀ q, E j q → E q j := by unfold E kernelLinks edge both erase fans;grind
  have play := reply.next jj ⟨k,back⟩
  rw [eq] at play
  rcases leave jk used out mirror play with ⟨v,hv,c⟩|⟨D,_,le,tail⟩
  · exact ⟨v,hv,fun i _ ij => by simp [c _ ij]⟩
  have same : clip E j D=edge (clip (kernelLinks h b k j W U) j D) k h := by
    apply grid_eq;unfold E clip edge;grind
  rw [same] at tail
  obtain ⟨v,hv,c⟩ := g.leaveJ wk gone wj D (n:=n-(size D+1)) (by omega) _ tail
  refine ⟨_,hv,?_⟩
  intro i ih ij
  rw [inc_other ij]
  exact c _ ih

#print axioms Rack.doubleLock


end Three
end
end UT3.Kernel
