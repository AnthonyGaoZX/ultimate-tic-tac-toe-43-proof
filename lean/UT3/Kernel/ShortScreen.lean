import UT3.Kernel.Twelve

/-! With one fewer X turn, the last delayed offer works with a blocking line in h even when O cannot take h. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Three
open Guard Late

variable {a b c d f g h i j k p q r t x y z : Sq} {m n l : Nat} {Z U W S T R V L : Sites}
    {v : Profile} {e w : Grid} {B : Goal} {u : Board} {z' : Tile} {o : Option Sq} {turn : Bool}


open Prefix Shift Attack

theorem Screen.short (s : Screen h b W T S U R p) (g : Monitor u h b W T S p)
    (time : n+2 ≤ size R + size U) (slots : grid u=fans h b W U R)
    (act : u.active=aim (fans h b W U R) h) : ¬Force (2*n) false u := by
  intro win
  have tiny : n<32 := by have := size_bound R;have := size_bound U;omega
  have zone := s.toFresh.zone
  have row := s.toLayout.row s.subU s.subR
  have hp : fans h b W U R h p := by rw [row];exact s.still
  have lim : Limit (fans h b W U R) h b W S (without T p) n := by
    intro le
    rw [row] at le ⊢
    refine ⟨s.toLayout.rich s.subU s.subR (by omega),?_⟩
    intro i vi
    exact Nat.le_trans (by omega) (s.cover vi)
  exact g.pick zone hp tiny lim slots act (win.weaken (by simp))
    (fun _ hk sk run => run.block zone hk sk hp tiny lim)

theorem Returned.bprice (t : Returned u b h U) (op : Opposite b h) : 2≤charge u b := by
  apply t.still
  intro k uk col
  have old : through b h 4 := by
    obtain ⟨l,hl,pts⟩ := op.2.1
    have all := (touch_three l).mp pts
    have diff := line_diff l hl
    unfold trio at all
    unfold different at diff
    refine ⟨op.1.2.2,op.1.1,op.1.2.1,l,hl,?_,?_,?_⟩ <;> unfold touches <;> grind
  exact (t.sub k uk).1.1 (small_iff.mp (one_third b h) _ _ col old)

theorem Returned.edge (t : Returned u b h U) (op : Opposite b h)
    (g : Sequence4 h b (ordinary b h) S p) (gone : ¬U p)
    (spread : ∀ i, ordinary b h i → ¬S i → U i)
    (wall : noLine (fun i => ¬S i ∧ i≠b)) :
    ¬Force (2*(4+size U)) false u := by
  let W := ordinary b h
  have s : Screen h b W W S U W p :=
    ⟨Fresh.whole ⟨g.toLayout,t.sub,fun _ a => a⟩ (fun _ r => ⟨spread _ r.1 r.2,r.1⟩),
      gone,g.sub _ g.sp⟩
  have watch : Monitor u h b W W S p := by
    refine ⟨g,g.nb,fun i _ => t.one i,?_,?_,.inr ?_⟩
    · rintro i ns (wi|rfl)
      · exact .inl (t.two _ (spread _ wi ns))
      exact .inl (t.bprice op)
    · intro i si empty
      rw [t.slots] at empty
      exact (empty (.inr (.inl ⟨rfl,g.sub _ si⟩))).elim
    intro l hl
    apply Classical.byContradiction
    intro no
    have := t.first
    exact wall l hl (by grind)
  exact s.short watch (by unfold W;rw [g.six];omega) t.slots
    (t.act.trans (by rw [t.slots]))

#print axioms Returned.edge

end Three
end
end UT3.Kernel
