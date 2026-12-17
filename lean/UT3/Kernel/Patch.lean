import UT3.Kernel.Aligned

/-! Returning to paired play after a detour. Each missing ordinary link reduces the time budget by one. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Cross
open Guard Late Prefix Shift Attack Three

variable {a b c d f g h i j k p q r t x y z : Sq} {m n l : Nat} {Z U W S T R V L P D J K : Sites}
    {v : Profile} {e w : Grid} {B : Goal} {u : Board} {z' : Tile} {o : Option Sq} {turn : Bool}


def patch (w : Grid) (d b : Sq) (J R : Sites) : Grid :=
  fun i j => w i j ∨ (i=d ∧ R j) ∨ (j=d ∧ R i) ∨ (i=b ∧ J j) ∨ (j=b ∧ J i)

theorem Links.row (s : Links w W m) (g : Layout d b W S)
    (sub : ∀ i, J i → W i) (subR : ∀ i, R i → W i) :
    patch w d b J R d=R := by
  have bd := g.bh
  have jj : ¬J d := fun y => g.nh (sub _ y)
  have rr : ¬R d := fun y => g.nh (subR _ y)
  have ww : ∀ j, ¬w d j := fun _ y => g.nh (s.src _ _ y)
  funext;unfold patch;grind

theorem Links.zone (s : Links w W m) (g : Layout d b W S)
    (sub : ∀ i, J i → W i) (subR : ∀ i, R i → W i)
    (spare : 4<size R) : Zone (patch w d b J R) d b W S W := by
  have bd := g.bh
  have nb := g.nb
  have nd := g.nh
  have jr := s.row g sub subR
  have dif : ∃ i, R i ∧ ¬S i := by
    apply Classical.byContradiction
    intro bad
    have := size_mono (S:=R) (T:=S) (by grind)
    have := g.four;omega
  refine ⟨⟨g,?_,?_,by rw [jr];exact subR,?_,fun i wi => .inl (s.loops i wi)⟩,
    fun _ x => x,by rw [jr];exact subR,by rw [jr];exact dif⟩
  · intro i j;have := s.sym i j;unfold patch;grind
  · intro i j y
    have := s.src i j
    unfold patch at y;unfold plus;grind
  have := s.src b b
  unfold patch;grind

theorem Links.secure (s : Links w W m) (g : Layout d b W S)
    (sub : ∀ i, J i → W i) (subR : ∀ i, R i → W i)
    (spare : 4<size R) (four : size J=4) (rc : R c) (sc : S c)
    (time : n+m≤size R+2) :
    Secure n (erase (patch w d b J R) d c) (some c) (Cap d b S W) := by
  let e := patch w d b J R
  have row : e d=R := s.row g sub subR
  have limit : Limit e d b W S W n := by
    intro le
    rw [row] at le ⊢
    have many (i : Sq) (vi : plus W b i) : n-size R+2 ≤ supply e W i := by
      rcases vi with wi|ib
      · have avail := s.reach i wi W (fun _ h => h)
        have step : supply w W i ≤ supply e W i := size_mono fun _ h => ⟨.inl h.1,h.2⟩
        have := g.six;omega
      subst i
      have enough : size J≤supply e W b := size_mono fun _ y =>
        ⟨.inr (.inr (.inr (.inl ⟨rfl,y⟩))),sub _ y⟩
      omega
    obtain ⟨i,ri⟩ := pick (S:=rest2 W S) (by rw [g.two];decide)
    refine ⟨⟨?_,i,ri,many i (.inl ri.1)⟩,fun i vi => Nat.le_trans (by omega) (many _ vi)⟩
    intro i vi
    exact Nat.le_trans (many _ vi) (size_mono (fun j h => ⟨h.1,.inl h.2⟩))
  exact (s.zone g sub subR spare).hold limit (by rw [s.row g sub subR];exact rc) sc

#print axioms Links.secure

end Cross
end
end UT3.Kernel
