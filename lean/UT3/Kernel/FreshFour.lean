import UT3.Kernel.Ends

/-! For the ply-24 release, any fresh loop fails to force a finish by 41. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Three
open Guard Late

variable {a b c d f g h i j k p q r t x y z : Sq} {m n l : Nat} {Z U W S T R V L : Sites}
    {v : Profile} {e w : Grid} {B : Goal} {u : Board} {z' : Tile} {o : Option Sq} {turn : Bool}


open Prefix Shift Attack

theorem threeMissing (sub : ∀ i, U i → W i) (count : size W=size U+3) :
    ∃ x y z, W x ∧ W y ∧ W z ∧ x<y ∧ y<z ∧ ∀ i, W i → (¬U i ↔ trio x y z i) := by
  have card := gapCount sub
  obtain ⟨p,wp,up⟩ := pick (S:=rest2 W U) (by omega)
  have sub' : ∀ i, U i → without W p i := fun _ z => ⟨sub _ z,fun e => up (e ▸ z)⟩
  have drop : size (without W p)+1=size W := drop_eq wp
  obtain ⟨x,y,⟨wx,xp⟩,⟨wy,yp⟩,xy,hot⟩ := twoMissing sub' (by omega)
  unfold without pair at hot
  rcases Fin.lt_or_lt_of_ne xp with lt|lt
  · rcases Fin.lt_or_lt_of_ne yp with last|last
    · exact ⟨x,y,p,wx,wy,wp,xy,last,by unfold trio;grind⟩
    exact ⟨x,p,y,wx,wp,wy,lt,last,by unfold trio;grind⟩
  exact ⟨p,x,y,wp,wx,wy,lt,xy,by unfold trio;grind⟩

theorem Freed.freshFour (t : Freed u b U) (op : Opposite b d) (num : size U=4) (uh : U h)
    (x : (h,h)∈u.moves) : ¬Force (2*(4+size U)) false (u.play true (h,h)) := by
  intro win
  obtain ⟨ret,w⟩ := t.freshAt (by decide : 4≤5) uh x win
  have drop : size (without U h)+1=size U := drop_eq uh
  have six : size (ordinary b h)=6 := num_outer ⟨op.1.1,Ne.symm ret.hb.1,Ne.symm ret.hb.2⟩
  obtain ⟨i,j,k,wi,wj,wk,ij,jk,miss⟩ := threeMissing ret.sub (by omega)
  exact ret.triple op (by omega) wi wj wk ij jk miss w

#print axioms Freed.freshFour

end Three
end
end UT3.Kernel
