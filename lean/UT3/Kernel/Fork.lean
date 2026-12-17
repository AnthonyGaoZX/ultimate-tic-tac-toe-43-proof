import UT3.Kernel.Trail

/-! Eight X turns remain. The directed special links are a path or a cycle. Cover the collinear and noncollinear cases. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Cross
open Guard Late Prefix Shift Attack Three

variable {a b c d f g h i j k p q r t x y z : Sq} {m n l : Nat} {Z U W S T R V L P D J K : Sites}
    {v : Profile} {e w : Grid} {B : Goal} {u : Board} {z' : Tile} {o : Option Sq} {turn : Bool}


theorem eight (op : Opposite b d) (wa : ordinary b d a) (wc : ordinary b d c)
    (ac : a≠c) (fg : f=b ∧ g=d ∨ f=d ∧ g=b) :
    let W := ordinary b d
    let J := left4 W a c
    let A := weave (clique W) f g a c d J J
    Defend 8 A (aim A f) (Held b d J) := by
  by_cases col : through a c d
  · exact aligned op wa wc col fg (by grind)
  obtain ⟨S,h,safe,sa,sc⟩ := pair4 op wa wc col
  let W := ordinary b d
  let J := left4 W a c
  have sub : ∀ i, J i → W i := fun _ y => y.1.1
  have cover : ∀ i, W i → ¬S i → J i := by unfold J left4 without;grind
  have card : size J=4 := left_size op.ordinary6 wa wc ac
  have na : ¬J a := by simp [J,left4,without]
  have nc : ¬J c := by simp [J,left4,without]
  have nb : ¬W b := h.nb
  have nd : ¬W d := h.nh
  have bd := h.bh
  have wa' : W a := wa
  dsimp only
  rcases fg with ⟨e,r⟩|⟨e,r⟩
  · subst f;subst g
    have eq : weave (clique W) b d a c d J J=trail (clique W) b d a J (plus J c) := by
      apply grid_eq;unfold weave trail edge patch plus;grind
    have five : size (plus J c)=5 := by
      have add : size (plus J c)=size J+1 := insert_eq nc
      omega
    have s : Walk (clique W) b d a W S J (plus J c) 0 :=
      ⟨h,Links.full W,sub,fun i y => y.elim (sub _) (fun e => e.symm ▸ wc),card,by omega,
       na,by unfold plus;grind,sa,safe,cover⟩
    change Defend 8 (weave (clique W) b d a c d J J) _ _
    rw [eq]
    intro B reply
    obtain ⟨v,hv,cap⟩ := s.use (n:=8) (by omega) _ reply
    exact ⟨_,hv,fromCap cap cover safe⟩
  subst f;subst g
  have s : Walk (clique W) b d c W S J J 0 :=
    ⟨h,Links.full W,sub,sub,card,Nat.le_of_eq card.symm,nc,nc,sc,safe,cover⟩
  let A := weave (clique W) d b a c d J J
  have give : A d a := by unfold A weave;grind
  have eq : erase A d a=edge (trail (clique W) b d c J J) a b := by
    apply grid_eq;unfold A weave trail edge patch erase clique;grind
  change Defend 8 A (aim A d) _
  intro B reply
  have play := reply.next give ⟨a,.inl ⟨wa,wa⟩,by grind⟩
  rw [eq] at play
  obtain ⟨v,hv,cap⟩ := s.pending sa na na ac (n:=8) (by omega) _ play
  refine ⟨_,hv,?_⟩
  rcases cap with c|c
  · exact fromCap c cover safe
  exact c.safe (fun _ y => .inl y) ((axisGap op wa).sub (by unfold plus trio;grind))

#print axioms eight

end Cross
end
end UT3.Kernel
