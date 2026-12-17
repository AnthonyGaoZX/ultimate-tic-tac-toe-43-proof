import UT3.Kernel.ThreePairs

/-! A profile test when X owns d. One visit is insufficient in b and in all fields of J. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Cross
open Guard Late Prefix Shift Attack Three

variable {a b c d f g h i j k p q r t x y z : Sq} {m n l : Nat} {Z U W S T R V L P D J K : Sites}
    {v : Profile} {e w : Grid} {B : Goal} {u : Board} {z' : Tile} {o : Option Sq} {turn : Bool}


def Held (b d : Sq) (J : Sites) (v : Profile) :=
  noLine (fun i => i=d ∨ (1≤v i ∧ (plus J b i → 2≤v i)))

theorem Held.start : Held b d J nilV := by
  apply (noLine.pair d d).sub
  simp [nilV,pair]

theorem Held.promote (t : Held b d J v) (up : U p)
    (sub : ∀ i, J i → U i) (gone : ¬J p) (pb : p≠b) : Held b d U (add p v) := by
  apply noLine.sub t
  rintro i (id|⟨one,two⟩)
  · exact .inl id
  by_cases ip : i=p
  · subst i
    have z := two (.inl up)
    rw [add_here] at z
    exact .inr ⟨by omega,fun h => by unfold plus at h;grind⟩
  rw [add_other ip] at one two
  exact .inr ⟨one,fun h => two (h.imp_left (sub i))⟩

theorem Held.won (h : Held b d J v) (basic : ∀ i, i≠d → 1≤charge u i)
    (price : ∀ i, plus J b i → 2≤charge u i) : ¬Kernel.Budget u n v := by
  rintro ⟨l,hl,pay⟩
  apply h l hl
  intro i hi
  by_cases id : i=d
  · exact .inl id
  exact .inr ⟨Nat.le_trans (basic _ id) (pay _ hi).1,
    fun a => Nat.le_trans (price i a) (pay _ hi).1⟩

theorem Ceiling.safe (s : Ceiling P T v) (sub : ∀ i, T i → plus J b i)
    (safe : noLine (plus P d)) : Held b d J v := by
  apply safe.sub
  rintro i (id|⟨one,two⟩)
  · exact .inr id
  left
  apply Classical.byContradiction
  intro no
  obtain ⟨bound,miss⟩ := s i no
  have ok : T i := Classical.byContradiction (fun t => by have := miss t;omega)
  have := two (sub i ok)
  omega

theorem fromCap (g : Cap d b S T v) (sub : ∀ i, T i → ¬S i → J i)
    (safe : noLine (plus S d)) : Held b d J v := by
  apply safe.sub
  rintro i (id|⟨one,two⟩)
  · exact .inr id
  by_cases id : i=d
  · exact .inr id
  left
  apply Classical.byContradiction
  intro no
  obtain ⟨bound,miss⟩ := g.2 i id no
  have ok : plus T b i := Classical.byContradiction (fun t => by have := miss t;omega)
  have := two (ok.imp_left (fun z => sub _ z no))
  omega

def left4 (W : Sites) (a c : Sq) := without (without W a) c

theorem left_size (six : size W=6) (wa : W a) (wc : W c) (ac : a≠c) :
    size (left4 W a c)=4 := by
  have x : size (without W a)+1=size W := drop_eq wa
  have y : size (left4 W a c)+1=size (without W a) :=
    drop_eq (S:=without W a) (p:=c) ⟨wc,Ne.symm ac⟩
  omega

theorem axisGap (op : Opposite b d) (wj : ordinary b d j) :
    noLine (trio b d j) := by
  apply noLine.three
  intro col
  have old : through b d 4 := by
    obtain ⟨l,hl,pts⟩ := op.2.1
    have all := (touch_three l).mp pts
    have diff := line_diff l hl
    unfold trio at all
    unfold different at diff
    refine ⟨op.1.2.2,op.1.1,op.1.2.1,l,hl,?_,?_,?_⟩ <;> unfold touches <;> grind
  exact wj.1.1 (small_iff.mp (one_third b d) _ _ col old)

end Cross
end
end UT3.Kernel
