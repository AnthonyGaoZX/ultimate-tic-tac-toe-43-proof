import UT3.Kernel.Crossing

/-! Passing from the count of spent cells to the last two choices. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Stripe
open Rim Ring

variable {a b c f g h i j k p q r t x y z : Sq} {m n : Nat} {Z U W S T R : Sites} {v d : Profile}
    {e w F : Grid} {P : Goal}


theorem Parallel.finish (s : Parallel Z U b F) (m : Marks e Z U T a b i d)
    (book : Ledger e Z U T b i d) (hit : e i g) (done : size T=0) :
    Table (erase e i g) Z U b g d F := by
  exact ⟨m.finish hit done s.base,s,fun t y => m.intoB _ y.1,book.endDiag m hit,
    fun pos h zh nh => book.road pos _ zh nh g,m.sealed done s.base.sub⟩

theorem Parallel.ending (s : Parallel Z U b F) : Ending Z U b F := by
  refine ⟨s.notB,?_,fun marks book use done => (s.finish marks book use done).close⟩
  intro p up
  obtain ⟨q,uq,qp⟩ := pick (S:=without U p)
    (by have := Attack.drop up;have := s.base.three;omega)
  exact ⟨q,uq,qp,s.within _ _ up uq⟩

theorem Parallel.wheel9 (s : Parallel (others a b) U b F) (ab : a≠b) (time : n≤9) :
    Secure n (wheel a b U) none (Two b (others a b) F) :=
  s.ending.wheel9 s.base ab time

theorem Parallel.fromParts (same : ∀ i j, Z i → Z j → ¬U i → ¬U j → i≠j → ¬F i j)
    (within : ∀ i j, U i → U j → ¬ F i j)
    (seven : size Z=7) (three : size U=3) (nb : ¬Z b) (sub : ∀ i,U i → Z i)
    (sym : Sym F) (deg : ∀ i, size (F i)≤2) (noneB : ∀ i, ¬F b i)
    (cold : ∃ p q, U p ∧ Z q ∧ p≠q ∧ (∀ y,¬F p y) ∧ (∀ y,¬F q y)) :
    Parallel Z U b F := by
  refine ⟨?_,sym,deg,noneB,within,same,cold⟩
  obtain ⟨p,q,up,zq,pq,_⟩ := cold
  exact ⟨seven,three,nb,sub,by simp [Sym,blank],
    fun i => by rw [size_zero (S:=blank i) (by simp [blank])]; decide,fun i => by simp [blank],
    ⟨p,q,sub _ up,zq,pq,by simp [blank],by simp [blank]⟩,by simp [blank]⟩

#print axioms Parallel.wheel9

end Stripe
end
end UT3.Kernel
