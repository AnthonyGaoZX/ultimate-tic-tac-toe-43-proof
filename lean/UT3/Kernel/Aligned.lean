import UT3.Kernel.Target

/-! When the two nearly complete fields lie on a line with d, either keep both out or keep b and the second field out. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Cross
open Guard Late Prefix Shift Attack Three

variable {a b c d f g h i j k p q r t x y z : Sq} {m n l : Nat} {Z U W S T R V L P D J K : Sites}
    {v : Profile} {e w : Grid} {B : Goal} {u : Board} {z' : Tile} {o : Option Sq} {turn : Bool}


set_option synthInstance.maxSize 3000 in
set_option maxHeartbeats 4400000 in
theorem select : ∀ b : Sq, b≠4 → ∀ d : Sq, b.val+d.val=8 →
    ∀ a, ordinary b d a → ∀ c, ordinary b d c → through a c d →
    let J := left4 (ordinary b d) a c
    ∃ z, J z ∧ noLine (fun i => without J z i ∨ pair b d i) ∧
      noLine (plus (plus (without J z) a) d) := by
  unfold left4 ordinary outer others through without noLine touches pair plus
  decide +kernel

theorem aligned (op : Opposite b d) (wa : ordinary b d a) (wc : ordinary b d c)
    (col : through a c d) (fg : f=b ∧ g=d ∨ f=d ∧ g=b) (tip : t=g ∨ t=f) :
    let W := ordinary b d
    let J := left4 W a c
    let A := weave (clique W) f g a c t J J
    Defend 8 A (aim A f) (Held b d J) := by
  let W := ordinary b d
  let J := left4 W a c
  obtain ⟨b4,sum⟩ := (opposites _ _).mp op
  obtain ⟨z,jz,no1,no2⟩ := select b b4 d sum a wa c wc col
  let S := without J z
  have eq : plus S z=J := by
    change J z at jz
    funext;unfold plus S without;grind
  have bd := op.1.2.2
  have card : size J=4 := left_size op.ordinary6 wa wc col.1
  have layout : Layout g f W (plus S z) := by
    rw [eq]
    refine ⟨fun _ y => y.1.1,by grind,?_,?_,op.ordinary6,card⟩ <;>
      unfold W ordinary outer others <;> grind
  have shape : Shape f g a c t W S z := by
    refine ⟨layout,wa,wc,col.1,?_,?_,tip,by simp [S,without]⟩ <;>
      rw [eq] <;> simp [J,left4,without]
  have s : Stage (clique W) f g a c t W S z J J 0 :=
    ⟨shape,Links.full W,fun _ a => a,fun _ r => by rw [eq];exact r,jz⟩
  dsimp only
  intro B play
  obtain ⟨v,hv,cap⟩ := s.three (n:=8) (by omega) _ play
  have sub : ∀ i, plus S z i → plus J b i := by rw [eq];exact fun _ v => .inl v
  refine ⟨v,hv,?_⟩
  rcases cap with protect|give
  · apply protect.safe sub
    apply no1.sub
    change ∀ i, plus (fun i => S i ∨ pair f g i) d i → S i ∨ pair b d i
    unfold plus pair
    grind
  exact give.safe sub no2

#print axioms aligned

end Cross
end
end UT3.Kernel
