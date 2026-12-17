import UT3.Kernel.FreeAt24

/-! All replies from b on ply 24 before the two special exits have been spent. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Three
open Guard Late

variable {a b c d f g h i j k p q r t x y z : Sq} {m n l : Nat} {Z U W S T R V L : Sites}
    {v : Profile} {e w : Grid} {B : Goal} {u : Board} {z' : Tile} {o : Option Sq} {turn : Bool}


open Prefix Shift Attack
variable {K : Sites}

def fast24 (b d : Sq) (K : Sites) (k : Sq) :=
  pair 4 d k ∧ ¬(K 4 ∧ K d) ∧ ReadyLine b d (without K k)

def horizon24 (b d : Sq) (K : Sites) (k : Sq) : Nat :=
  if fast24 b d K k then 13 else 19

theorem Frame.at24 (s : Frame u b d K) (num : size K=5) (ok : K k) :
    ExactLeft (horizon24 b d K k) true (u.play false (b,k)) := by
  by_cases sk : pair 4 d k
  · by_cases both : K 4 ∧ K d
    · have delay : ¬fast24 b d K k := fun z => z.2.1 both
      rw [horizon24,ite_eq_right delay]
      by_cases k4 : k=4
      · subst k
        have drop : size (without K 4)+1=size K := drop_eq ok
        apply (s.unopened ok).release24 s.op (by omega)
        intro gone
        exact (gone ⟨both.2,Ne.symm s.op.1.2.1⟩).elim
      have r := (s.first both.1 both.2 sk (fun i => (k4 i).elim)).1.1
      rw [num] at r
      exact r
    obtain ⟨t,re,one⟩ := s.second ok sk both
    have drop : size (without K k)+1=size K := drop_eq ok
    have tx := s.setup
    rw [re] at tx
    by_cases line : ReadyLine b d (without K k)
    · rw [horizon24,ite_eq_left (show fast24 b d K k from ⟨sk,both,line⟩)]
      exact (tx.exact s.op ⟨ok,sk⟩ one (by omega) line).2
    have delay : ¬fast24 b d K k := fun z => line z.2.2
    rw [horizon24,ite_eq_right delay]
    have exactDD := (t.endgame tx ⟨ok,sk⟩ one (by omega) line).2
    rcases sk with k4|kd
    · subst k
      apply (s.unopened ok).release24 s.op (by omega)
      exact fun _ => exactDD.2 _ (by omega)
    subst k
    have r := ((s.released (fun z => both ⟨z,ok⟩)).2.last exactDD).1
    rw [show 2*(5+size (without K d))+1=19 by omega] at r
    exact r
  have delay : ¬fast24 b d K k := fun z => sk z.1
  rw [horizon24,ite_eq_right delay]
  have r := (s.keep ok (fun z => sk (.inl z)) (fun z => sk (.inr z))).1.1
  rw [num] at r
  exact r

#print axioms Frame.at24

end Three
end
end UT3.Kernel
