import UT3.Kernel.Keep

/-! Extend one or two prescribed ordinary labels to four. The union with the opposite hub is line-free. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Guard

variable {a b c d f g h i j k p q r t x y z : Sq} {m n l : Nat} {Z U W S T R V L : Sites}
    {v : Profile} {e w : Grid} {B : Goal}

open Attack

def codes := [171,355,397,229,174,334,398,362,426,173,425,236,227,234,419,230,395,206,299,110]

set_option synthInstance.maxSize 2000 in
set_option maxHeartbeats 4000000 in
theorem contains : ∀ b h p q : Sq, b≠4 → b.val+h.val=8 → ordinary b h p → ordinary b h q →
    ¬through p q h →
    ∃ u ∈ codes, member u 4 = false ∧ member u b = false ∧ member u h = true ∧
      member u p = true ∧ member u q = true ∧ countCode u = 5 ∧ aligns (member u) = false := by
  unfold ordinary outer others through touches
  decide +kernel

theorem pair4 (op : Opposite b h) (wp : ordinary b h p) (wq : ordinary b h q)
    (no : ¬through p q h) :
    ∃ S, Layout h b (ordinary b h) S ∧ noLine (plus S h) ∧ S p ∧ S q := by
  obtain ⟨b4,sum⟩ := (Shift.opposites b h).mp op
  obtain ⟨u,_,a,bn,yes,pp,qq,num,ok⟩ := contains b h p q b4 sum wp wq no
  let L : Sites := fun i => member u i = true
  have lh : L h := yes
  have card : size L = 5 := by
    have eq (j) : bit (member u j = true) = if member u j then 1 else 0 := by
      cases member u j <;> simp
    simp only [size,L,eq]
    exact num
  have safe : noLine L := by
    intro l hl win
    obtain ⟨one,two,three⟩ := (touch_three _).mp win
    have yes : aligns (member u) = true := List.any_eq_true.mpr ⟨l,hl,by
      unfold L at one two three
      simp [one,two,three]⟩
    grind
  refine ⟨without L h,⟨?_,op.1.2.2,by simp [ordinary,outer,others],by simp [ordinary,outer],
    op.ordinary6,?_⟩,?_,⟨pp,wp.2⟩,⟨qq,wq.2⟩⟩
  · intro i hi
    have li := hi.1
    unfold L at li
    exact ⟨⟨by grind,by grind⟩,hi.2⟩
  · have := drop_eq lh
    unfold without
    omega
  exact safe.sub (fun _ y => y.elim And.left (fun eq => eq.symm ▸ lh))

theorem one4 (op : Opposite b h) (wp : ordinary b h p) :
    ∃ S, Layout h b (ordinary b h) S ∧ noLine (plus S h) ∧ S p := by
  obtain ⟨S,g,ok,hp,_⟩ := pair4 op wp wp (fun x => x.1 rfl)
  exact ⟨S,g,ok,hp⟩

#print axioms pair4

end Guard
end
end UT3.Kernel
