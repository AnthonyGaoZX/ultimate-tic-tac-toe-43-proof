import UT3.Kernel.OppositeLines

/-! Play kb. Each remaining spoke that could survive until the wheel is confined to one parallel line. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Stripe
open Rim Ring

variable {a b c f g h i j k p q r t x y z : Sq} {m n : Nat} {Z U W S T R : Sites} {v d : Profile}
    {e w F : Grid} {P : Goal}


theorem throughLine {l : Line} (s : Twin e 4 b f False) (col : through 4 b k)
    (opp : b.val+k.val=8) (cold : T k) (nl : noLine (hot 4 b T))
    (ak : e 4 k) (ka : e k 4) (kb : e k b) (use : e f k)
    (one : size (fromZ e 4 b 4) ≤ 1)
    (valid : l∈lines) (hits : ∀ p, touches l p → outer 4 b k p ∧ ¬e b p)
    (time : n+1 ≤ credit e 4 b) :
    Defend n (erase e f k) (aim (erase e f k) k) (Delay 4 b T) := by
  have zk : others 4 b k := ⟨col.2.1,col.2.2.1⟩
  have atF := s.atF
  have ab := s.ne
  have out (p) (t : touches l p) := (hits p t).1
  have left : size (intoZ e 4 b 4) ≤ 1 := by have := s.path;omega
  have sub (p) (u : extra (turn e f k b) 4 b p) :
      outer 4 b k p ∧ ¬touches l p := by
    obtain ⟨⟨zp,openB⟩,_⟩ := u
    have pk : p≠k := fun eq => openB.2 ⟨eq,rfl⟩
    have pe : ¬e p 4 := fun z => pk (small_iff.mp one p k ⟨zp,z⟩ ⟨zk,ka⟩)
    have ep : ¬e 4 p := fun z => pk (small_iff.mp left p k ⟨zp,z⟩ ⟨zk,ak⟩)
    refine ⟨⟨zp,pk⟩,?_⟩
    intro onL
    have same := s.matchZ _ zp
    rw [bit_false pe,bit_false ep,bit_false (hits _ onL).2,bit_true openB.1.1] at same
    omega
  have next : Continuation 4 b k T (extra (turn e f k b) 4 b) := by
    intro V incl take m limit
    have smaller (p) (vp : V p) := sub p (incl p vp)
    by_cases small : size V≤2
    · exact wheel8 ab (fun p t => (take _ t).1) cold col (by omega) limit
    obtain ⟨r,hr,both⟩ := columns b k (Ne.symm ab) opp l valid out
    have le : size V ≤ size (touches r) := size_mono fun p vp => (both _).mpr (smaller p vp)
    rw [lineCount _ hr] at le
    have par := divide col opp cold nl valid out smaller (by omega)
    exact (par.wheel9 ab (n:=m) (by omega)).mono fun _ hh => hh.delay col cold
  intro B O
  obtain ⟨after,cost⟩ := s.outer_step zk use kb (.inr rfl) (by simp) (by grind)
  have reply : erase e f k k b := ⟨kb,fun t => zk.2 t.2.symm⟩
  exact reduceHub after col next (n:=n) (by omega) _ (O.next reply after.open)

#print axioms throughLine

end Stripe
end
end UT3.Kernel
