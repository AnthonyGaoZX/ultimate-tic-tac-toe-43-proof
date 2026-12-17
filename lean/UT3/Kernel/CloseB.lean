import UT3.Kernel.Aside

/-! With at least two earlier paired exits, O can obtain the hub b whenever b and h have a common third point. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Three
open Guard Late

variable {a b c d f g h i j k p q r t x y z : Sq} {m n l : Nat} {Z U W S T R V L : Sites}
    {v : Profile} {e w : Grid} {B : Goal} {u : Board} {z' : Tile} {o : Option Sq} {turn : Bool}


open Prefix Shift Attack

def block4 (p q k i : Sq) := i==4 || i==p || i==q || i==k

set_option synthInstance.maxSize 3000 in
set_option maxHeartbeats 5000000 in
theorem lineB : ∀ b h p q : Sq, b≠4 → others 4 b h → ordinary b h p → ordinary b h q →
    p≠q → (∀ i, ¬through b i h) ∨
      ∃ k : Sq, ordinary b h k ∧ aligns (block4 p q k)=true := by
  unfold ordinary outer others through touches
  decide +kernel

theorem hotPair (op : others 4 b h) (b4 : b≠4) (sub : ∀ i, U i → ordinary b h i) (few : size U≤4) :
    ∃ p q, ordinary b h p ∧ ordinary b h q ∧ p≠q ∧ ¬U p ∧ ¬U q := by
  let W := ordinary b h
  let H : Sites := fun i => W i ∧ ¬U i
  have big : 2≤size H := by
    have z := partition W U
    have eq : size (fun i => W i ∧ U i) = size U := size_eq (by unfold W;grind)
    have six : size W=6 := num_outer ⟨Ne.symm b4,Ne.symm op.1,Ne.symm op.2⟩
    unfold H;omega
  obtain ⟨p,hp⟩ := pick (S:=H) (by omega)
  have drop : size (without H p)+1=size H := drop_eq hp
  obtain ⟨q,hq,qp⟩ := pick (S:=without H p) (by omega)
  exact ⟨p,q,hp.1,hq.1,Ne.symm qp,hp.2,hq.2⟩

theorem Aside.mark (t : Aside u b h U) (wi : ordinary b h i) (gone : ¬U i) :
    digit (u.atF b) i=2 := by
  have closed : ¬grid u b i := by
    rw [t.slots]
    have ib := wi.1.2
    have ih := wi.2
    unfold edge wheel others;grind
  have not0 := mt (grid_iff _ _ _).mpr closed
  have not1 : digit (u.atF b) i≠1 := fun z => wi.1.2 (t.single i z)
  have top : digit (u.atF b) i<3 := Nat.mod_lt _ (by decide)
  omega

theorem Aside.lock (t : Aside u b h U) (few : size U≤4) (nonempty : 0<size U) :
    ∃ k, U k ∧ Shields (u.play false (b,k)) b h := by
  obtain ⟨p,q,wp,wq,pq,np,nq⟩ := hotPair t.oh (Ne.symm t.ne) t.sub few
  obtain ⟨a,ua⟩ := pick nonempty
  rcases lineB b h p q (Ne.symm t.ne) t.oh wp wq pq with no|⟨r,wr,good⟩
  · exact ⟨a,ua,fun _ => no⟩
  have sel : ∃ k, U k ∧ (r=k ∨ digit (u.atF b) r=2) := by
    by_cases ur : U r
    · exact ⟨r,ur,.inl rfl⟩
    exact ⟨a,ua,.inr (t.mark wr ur)⟩
  obtain ⟨k,uk,caseR⟩ := sel
  have o := (t.out uk).1
  let w := u.play false (b,k)
  have no : owner (u.atF b)≠1 := by
    intro yes
    have z := t.basic b
    unfold charge at z;rw [owner_zero yes] at z;omega
  have boss : Reliable (w.atF b) := by
    have eq : w.atF b = put (u.atF b) false k := by simp [w,Board.atF,Board.play]
    rw [eq];exact Reliable.send (legal_parts o).2 no
  have mark (i : Sq) (m : block4 p q r i=true) : digit (w.atF b) i=2 := by
    simp [block4] at m
    have hp := t.mark wp np
    have hq := t.mark wq nq
    have h4 := t.four
    unfold w
    rw [cells_after o];simp only [color];grind
  have win : OLine (w.atF b) := by
    obtain ⟨l,hl,x⟩ := List.any_eq_true.mp good
    simp only [Bool.and_eq_true] at x
    exact List.any_eq_true.mpr ⟨l,hl,by simp [mark _ x.1.1,mark _ x.1.2,mark _ x.2]⟩
  refine ⟨k,uk,?_⟩
  have gone : charge w b=32 := by
    unfold charge
    rw [show cost (w.atF b) = smallCost (w.atF b) from infoCost.property _]
    simp [smallCost,boss.good win]
  intro v;change charge w b<32 at v;omega

theorem Freed.forbidB (t : Freed u b U) (uh : U h) (small : size U ≤ 5)
    (flat : noLine (trio 4 b h)) (x : (h,b)∈u.moves) : ¬Force (2*(5+size U)) false (u.play true (h,b)) := by
  intro win
  have drop : size (without U h)+1=size U := drop_eq uh
  have s := t.odd uh x
  by_cases left : 0<size (without U h)
  · obtain ⟨k,uk,safe⟩ := s.lock (by omega) left
    obtain ⟨new,hold,ok⟩ := s.decay uk safe (win.weaken (by omega))
    exact new.wait hold flat ok
  exact s.finish flat (win.weaken (by omega))

#print axioms Freed.forbidB

end Three
end
end UT3.Kernel
