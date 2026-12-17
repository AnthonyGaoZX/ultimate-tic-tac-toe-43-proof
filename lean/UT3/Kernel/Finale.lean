import UT3.Kernel.Attack

/-! Once both exceptional replies have been played, count the two remaining rows together. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Attack

variable {u : Plain} {i j k f g p a b c d t : Sq} {n : Nat} {A D S P : Sites}


theorem notC : ¬ ordinary c d c := fun v => v.1.2 rfl
theorem notD : ¬ ordinary c d d := fun v => v.2 rfl

theorem drop (h : A k) : size (without A k) + 1 = size A :=
  drop_eq (S:=A) h

/-- The row in play has a move left, except possibly after the target bound.
When c is in play there is exactly one index available only in c. -/
def Flow (c d f : Sq) (A D : Sites) :=
  (f=d ∧ ∀ i, A i → D i) ∨
  (f=c ∧ ∃ z, A z ∧ ¬D z ∧ ∀ i, A i → ¬D i → i=z)

structure Post (u : Plain) (c d : Sq) (A D : Sites) : Prop where
  stock : Loaded u c d A D
  wonD : u.owns d=1
  sc : ∀ i, slots u c i ↔ A i
  sd : ∀ i, slots u d i ↔ D i
  aw : ∀ i, A i → ordinary c d i
  dw : ∀ i, D i → ordinary c d i

theorem Post.protectC (h : Post u c d A D) : guard (putO u c k) 4 c := by
  intro i hi
  exact o_clear (h.stock.support (Or.inr h.wonD) _ hi) hi.2

theorem Post.protectD (h : Post u c d A D) : guard (putO u d k) 4 c := by
  intro i hi
  by_cases eq : i=d
  · subst i; exact Or.inr (o_protect h.wonD)
  exact o_clear (h.stock.clear i ⟨hi,eq⟩) eq

theorem Post.moveC (h : Post u c d A D) (op : Opposite c d) (m : A k) :
    Post (answer u c k k (target D c d k)) c d (without A k) D := by
  have ne := op.1.2.2
  have ne1 := (h.aw k m).1.2
  have ne2 := (h.aw k m).2
  refine ⟨h.stock.advance op notC,x_protect (o_protect h.wonD),?_,?_,
    fun i hi => h.aw i hi.1,h.dw⟩
  · intro i
    simp [two_slots,erase,h.sc,without,Ne.symm ne1]
  intro i
  simp [two_slots,erase,h.sd,Ne.symm ne,Ne.symm ne2]

theorem Post.moveD (h : Post u c d A D) (op : Opposite c d) (m : D k) :
    Post (answer u d k k (target A c d k)) c d A (without D k) := by
  have ne := op.1.2.2
  have ne1 := (h.dw k m).1.2
  have ne2 := (h.dw k m).2
  refine ⟨(h.stock.swap.advance op notD).swap,x_protect (o_protect h.wonD),?_,?_,
    h.aw,fun i hi => h.dw i hi.1⟩
  · intro i
    simp [two_slots,erase,h.sc,ne,Ne.symm ne1]
  intro i
  simp [two_slots,erase,h.sd,without,Ne.symm ne2]

theorem Flow.afterD (sub : ∀ i, A i → D i) :
    Flow c d (target A c d k) A (without D k) := by
  unfold target
  split
  · exact .inr ⟨rfl,k,by assumption,fun h => h.2 rfl,by unfold without; grind⟩
  exact .inl ⟨rfl,by unfold without; grind⟩

theorem Flow.afterC (m : A k)
    (gap : ∃ z, A z ∧ ¬D z ∧ ∀ i, A i → ¬D i → i=z) :
    Flow c d (target D c d k) (without A k) D := by
  obtain ⟨z,hz,nz,uniq⟩ := gap
  unfold target
  split
  · exact .inr ⟨rfl,z,⟨hz,by grind⟩,nz,fun i h e => uniq i h.1 e⟩
  exact .inl ⟨rfl,by unfold without; grind⟩

theorem post (op : Opposite c d) (h : Post u c d A D)
    (flow : Flow c d f A D) (act : Active u f)
    (cnt : size A + size D = n+1) : Can (2*n) false u := by
  induction n generalizing A D f u with
  | zero => exact h.stock.finish op h.wonD (by omega)
  | succ n ih =>
    have safe := (h.stock.support (Or.inr h.wonD)).safe
    rcases flow with ⟨rflD,sub⟩|⟨rflC,gap⟩
    · subst f
      have le := size_mono sub
      obtain ⟨p,hp⟩ := pick (S:=D) (by omega)
      apply forceO act safe ⟨p,(h.sd p).mpr hp⟩
      intro k hk
      have m := (h.sd k).mp hk
      apply forceX (Post.protectD (k:=k) h).safe (allows_dest u d k)
        (h.stock.swap.room notD (h.dw k m) m)
      apply ih (h.moveD op m) (Flow.afterD sub) arrived
      have := drop m
      omega
    subst f
    obtain ⟨p,hp,more⟩ := gap
    apply forceO act safe ⟨p,(h.sc p).mpr hp⟩
    intro k hk
    have m := (h.sc k).mp hk
    apply forceX (Post.protectC (k:=k) h).safe (allows_dest u c k)
      (h.stock.room notC (h.aw k m) m)
    apply ih (h.moveC op m) (Flow.afterC m ⟨p,hp,more⟩) arrived
    have := drop m
    omega

end Attack
end
end UT3.Kernel
