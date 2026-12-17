import UT3.Kernel.SpentPlans

/-! If h has already been used, X hh can exploit no line through 4,b,h unless h=d. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Three
open Guard Late

variable {a b c d f g h i j k p q r t x y z : Sq} {m n l : Nat} {Z U W S T R V L : Sites}
    {v : Profile} {e w : Grid} {B : Goal} {u : Board} {z' : Tile} {o : Option Sq} {turn : Bool}


open Prefix Shift Attack

theorem Freed.takeSpent (t : Freed u b U) (oh : others 4 b h)
    (flat : ¬through 4 b h) (spent : ¬U h) (x : (h,h)∈u.moves) :
    let w := u.play true (h,h)
    Carried w b h U (ordinary b h) ∧ 2 ≤ charge w b := by
  let Z : Sites := fun _ => False
  have safe : noLine (plus Z h) := (noLine.pair h h).sub (by unfold plus Z pair;grind)
  have dry : Dry u h b Z Z :=
    ⟨t.toStamp.label h,noLine.three flat,t.basic,fun _ _ _ z => z.elim,.inl safe⟩
  have s := dry.hit (T:=Z) x (.inl rfl) (.inl safe) (fun _ _ _ z => z.elim)
  have sub : ∀ i, U i → ordinary b h i :=
    fun i ui => ⟨t.sub _ ui,fun e => spent (e ▸ ui)⟩
  have low : 2≤charge (u.play true (h,h)) b := by
    simpa [Ne.symm oh.2] using Nat.le_trans (t.two b (.inl rfl)) (cost_step x true b)
  refine ⟨⟨⟨Ne.symm t.ne,oh,sub,fun _ v => v,?_,next_active _ _ _ _,s.marks,s.one,?_⟩,
    noLine.three flat,fun _ => low⟩,low⟩
  · rw [grid_play x,t.slots]
    apply grid_eq
    have hb := oh.2
    unfold erase wheel fans ordinary outer;grind
  intro i ui
  simpa [(sub _ ui).2] using Nat.le_trans (t.two i (.inr ui)) (cost_step x true i)

theorem Carried.useSpent (t : Carried u b h U (without (ordinary b h) k))
    (price : 2≤charge u b) (paint : k≠b → digit (u.atF h) k=2)
    (hot : ∀ i, ordinary b h i → (¬U i ↔ pair x y i))
    (plan : SpentTest b h x y (m,p,k)) (time : n≤4+size U) :
    ¬Force (2*n) false u := by
  obtain ⟨mb,mh,m4,mk,num,nl,off,_,last⟩ := plan
  have w : Layout h b (ordinary b h) (routeMask m) := square4 t.b4 t.oh mb mh m4 num
  have big : 5 ≤ size (without (ordinary b h) k) := by
    have step : size (ordinary b h) ≤ size (without (ordinary b h) k)+1 := drop_le _ _
    have := w.six;omega
  have cost : n+1≤size (without (ordinary b h) k)+size U := by omega
  have panel : Panel b h U (without (ordinary b h) k) (routeMask m) := by
    refine ⟨w,?_,?_⟩
    · intro i si
      exact ⟨w.sub _ si,by unfold routeMask at si;grind⟩
    rintro i ⟨wi,ik⟩ no
    exact Classical.byContradiction (fun a =>
      off _ wi ik (by unfold routeMask at no;grind) ((hot _ wi).mp a))
  by_cases ph : p=h
  · exact t.limit panel (.inr price) (extend_no (last.1 ph)) big cost
  obtain ⟨tp,sp,early,wall⟩ := last.2 ph
  have gone := (hot p (w.sub p sp)).mpr tp
  apply t.delay panel (.inr price) sp gone (trimSet _ nl) _ _ big cost
  · exact (trimSet _ early).sub (fun _ z => by simpa [routeMask,listed,plus,without] using z)
  right
  intro l hl
  apply Classical.byContradiction
  intro bad
  apply trimSet _ wall l hl
  intro i hi
  simp [loss]
  unfold routeMask at bad
  grind

theorem Carried.fourSpent (t : Carried u b h U (ordinary b h)) (price : 2≤charge u b)
    (op : Opposite b d) (hd : h≠d) (num : size U=4) : ¬Force (2*(4+size U)) false u := by
  have six : size (ordinary b h)=6 := num_outer ⟨op.1.1,Ne.symm t.oh.1,Ne.symm t.oh.2⟩
  obtain ⟨x,y,wx,wy,xy,hot⟩ := twoMissing t.sub (by omega)
  have sum := ((opposites b d).mp op).2
  have plan := checkSpent b t.b4 h t.oh (by intro e;exact hd (Fin.ext (by omega))) x wx y wy xy
  generalize readSpent b h x y=s at plan
  obtain ⟨m,p,k⟩ := s
  have keep := plan
  obtain ⟨_,_,_,_,_,_,_,remove,_⟩ := plan
  rcases remove with kb|⟨wk,tk,safe⟩
  · have eq : without (ordinary b h) k=ordinary b h := by
      funext;unfold without ordinary Kernel.outer others;grind
    have new : Carried u b h U (without (ordinary b h) k) := eq.symm ▸ t
    exact new.useSpent price (by grind) hot keep (Nat.le_refl _)
  intro win
  have gone := (hot _ wk).mpr tk
  rw [show 4+size U=(3+size U)+1 by omega] at win
  obtain ⟨new,w,paint⟩ := t.remove wk gone sum (safe _ sum) (by omega : 3+size U≤4+size U) win
  have low : 2≤charge (pairPlay u h k k h) b := by
    unfold charge pairPlay
    rw [untouched _ _ (Ne.symm wk.1.2),untouched _ _ (Ne.symm t.oh.2)]
    exact price
  exact new.useSpent low (fun _ => by rw [paint];simp) hot keep (by omega) w

#print axioms Carried.fourSpent

end Three
end
end UT3.Kernel
