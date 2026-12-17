import UT3.Kernel.Spent

/-! Using four fields from a pool R that may already have lost one matched pair. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Three
open Guard Late

variable {a b c d f g h i j k p q r t x y z : Sq} {m n l : Nat} {Z U W S T R V L : Sites}
    {v : Profile} {e w : Grid} {B : Goal} {u : Board} {z' : Tile} {o : Option Sq} {turn : Bool}


open Shift Attack Prefix

structure Panel (b h : Sq) (U R S : Sites) : Prop extends Layout h b (ordinary b h) S where
  keep : ∀ i, S i → R i
  spread : ∀ i, R i → ¬S i → U i

def SecureB (u : Board) (b : Sq) (S : Sites) : Prop :=
  noLine (plus S b) ∨ 2 ≤ charge u b

theorem Carried.supply (t : Carried u b h U R) (g : Panel b h U R S) (large : 5 ≤ size R) :
    Fresh h b (ordinary b h) R S U R := by
  refine ⟨⟨g.toLayout,fun _ ui => t.outer _ (t.sub _ ui),t.outer⟩,t.outer,g.keep,t.sub,
    fun _ ri => ri,fun _ z => ⟨g.spread _ z.1 z.2,z.1⟩,?_⟩
  apply Classical.byContradiction
  intro bad
  have small : size R ≤ size S := size_mono (by unfold rest2 at bad;grind)
  have := g.four
  omega

theorem Carried.restrict (t : Carried u b h U R) (g : Panel b h U R S) (ok : SecureB u b S)
    (i : Sq) (ns : ¬S i) (a : plus R b i) :
    2 ≤ charge u i ∨ i=b ∧ noLine (plus S b) := by
  rcases a with ri|rfl
  · exact .inl (t.two _ (g.spread _ ri ns))
  exact ok.elim (fun y => .inr ⟨rfl,y⟩) (fun z => .inl z)

theorem Carried.limit (t : Carried u b h U R) (g : Panel b h U R S) (ok : SecureB u b S)
    (safe : noLine (plus S h)) (large : 5 ≤ size R) (time : n+1 ≤ size R+size U) :
    ¬Force (2*n) false u := by
  intro win
  have few : n ≤ 16 := by
    have bound := size_mono t.outer
    have := size_bound U
    rw [g.six] at bound;omega
  apply (t.supply g large).resist time
  refine ⟨u,.inl ⟨t.marks,t.flat,t.one,fun i _ => t.restrict g ok i,.inl safe⟩,by omega,
    t.slots,t.act.trans (by rw [t.slots]),win.weaken (by simp)⟩

def Covered (h : Sq) (R S : Sites) := noLine (fun i => (i=4 ∨ i=h ∨ R i) ∧ ¬S i)

theorem Carried.delay (t : Carried u b h U R) (g : Panel b h U R S) (ok : SecureB u b S)
    (sp : S p) (gone : ¬U p) (later : noLine S) (early : noLine (plus (without S p) h))
    (wall : Wall u h S) (large : 5 ≤ size R) (time : n+1 ≤ size R+size U) :
    ¬Force (2*n) false u := by
  have f : Screen h b (ordinary b h) R S U R p := ⟨t.supply g large,gone,g.keep _ sp⟩
  have watch : Watch u h b (ordinary b h) R S p := by
    refine ⟨⟨⟨g.toLayout,sp,early,later⟩,fun z => g.nb (t.outer _ z),fun i _ => t.one i,
      t.restrict g ok,?_,wall⟩,.inl ⟨t.flat,t.marks,t.one⟩⟩
    · intro i si empty
      rw [t.slots] at empty
      exact (empty (.inr (.inl ⟨rfl,g.keep _ si⟩))).elim
  exact f.guard watch time t.slots (t.act.trans (by rw [t.slots]))

#print axioms Carried.delay

end Three
end
end UT3.Kernel
