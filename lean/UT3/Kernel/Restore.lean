import UT3.Kernel.FreeLoop

/-! Two ways to pay for the last visit. X may still need three distinct fields, or O may have completed b,4,h. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Three
open Guard Late

variable {a b c d f g h i j k p q r t x y z : Sq} {m n l : Nat} {Z U W S T R V L : Sites}
    {v : Profile} {e w : Grid} {B : Goal} {u : Board} {z' : Tile} {o : Option Sq} {turn : Bool}


open Shift Attack

theorem cost_of_pair (z : Tile) (mark : ∀ j, digit z j=1 → pair b h j)
    (valid : 1≤cost z) (safe : ∀ k, digit z k=0 → ¬through b h k) :
    2≤cost z := by
  have no : owner z≠1 := fun x => by rw [owner_zero x] at valid;omega
  apply min_price no _ (by decide)
  intro l hl
  by_cases done : 2 ≤ triple (spotCost z) l
  · exact done
  have present : ∃ i, touches l i ∧ ¬pair b h i := by
    apply Classical.byContradiction
    intro bad
    exact noLine.pair b h l hl (by grind)
  obtain ⟨k,hk,notPair⟩ := present
  have low : spotCost z k < 2 := by
    rcases hk with rfl|rfl|rfl <;> unfold triple at done <;> omega
  have openK : digit z k=0 := by
    have nx : digit z k≠1 := fun x => notPair (mark _ x)
    unfold spotCost at low
    split at low <;> grind
  have one : spotCost z k=1 := by simp [spotCost,openK]
  apply False.elim
  apply noLine.three (safe k openK) l hl
  intro i hi
  by_cases ik : i=k
  · exact .inr (.inr ik)
  have zero : spotCost z i=0 := by
    rcases hk with e|e|e <;> rcases hi with f|f|f <;>
      unfold triple at done <;> grind
  have px : digit z i=1 := by
    unfold spotCost at zero;split at zero <;> grind
  have yes := mark _ px
  unfold pair at yes; unfold trio;grind

theorem Returned.left (t : Returned u b h U) :
    grid u b=U ∧ grid u h=ordinary b h := by
  have bh := Ne.symm t.hb.2
  have nb : ¬ordinary b h b := by simp [ordinary,outer,others]
  have nh : ¬ordinary b h h := by simp [ordinary,outer]
  have uh : ¬U h := fun v => nh (t.sub _ v)
  rw [t.slots]
  constructor <;> funext j <;> unfold fans <;> grind

theorem Returned.still (t : Returned u b h U)
    (safe : ∀ k, U k → ¬through b h k) : 2 ≤ charge u b := by
  apply cost_of_pair _ t.single (t.one b)
  intro k slot
  exact safe _ (by rw [← t.left.1];exact (grid_iff _ _ _).mpr slot)

theorem Returned.flat (t : Returned u b h U) (g : Selection b h U S)
    (no : ¬through 4 b h) (rest : noLine (plus S b) ∨ ∀ k, U k → ¬through b h k) :
    ¬Force (2*(5+size U)) false u := by
  apply g.start t.sub t.slots t.act
  left
  refine ⟨t.marks,noLine.three no,t.one,?_,.inl g.safe⟩
  rintro i _ ns (wi|ib)
  · exact .inl (t.two _ (g.spread _ wi ns))
  subst i
  exact rest.elim (fun clean => .inr ⟨rfl,clean⟩) (fun z => .inl (t.still z))

theorem Returned.attack (t : Returned u b h U) (g : Selection b h U S)
    (op : Opposite b h) (winH : Far.lineOf (plus S b)) (winB : Far.lineOf (plus S 4)) :
    ¬Force (2*(5+size U)) false u := by
  have bh : b≠h := Ne.symm t.hb.2
  have onS (j : Sq) (sj : S j) : grid u h j := by
    rw [t.left.2]
    exact g.sub _ sj
  have high : Band u h S := by
    obtain ⟨l,hl,ok⟩ := winH
    refine ⟨t.high,l,hl,?_⟩
    intro i hi
    rcases ok i hi with si|rfl
    · exact .inr ⟨si,onS i si⟩
    exact .inl t.first
  have low : Band u b S := by
    obtain ⟨l,hl,ok⟩ := winB
    refine ⟨t.low,l,hl,?_⟩
    intro i hi
    rcases ok i hi with si|i4
    · by_cases slot : grid u b i
      · exact .inr ⟨si,slot⟩
      have nz := mt (grid_iff _ _ _).mpr slot
      have wi := g.sub _ si
      have no : digit (u.atF b) i≠1 := by
        intro v
        have := t.single _ v
        unfold pair at this
        have := wi.1.2
        have := wi.2
        grind
      have lt : digit (u.atF b) i < 3 := Nat.mod_lt _ (by decide)
      exact .inl (by omega)
    subst i;exact .inl t.second
  have force : Pressure u h b S := by
    obtain ⟨l,hl,all⟩ := op.2.1
    refine ⟨⟨l,hl,by unfold trio at all ⊢;grind⟩,t.mid,.inl high,low,
      fun v => g.nh (g.sub _ v),fun v => g.nb (g.sub _ v)⟩
  have two := t.still (by
    intro k uk col
    have old : through b h 4 := by
      obtain ⟨l,hl,pts⟩ := op.2.1
      have all := (touch_three l).mp pts
      have diff := line_diff l hl
      unfold trio at all
      unfold different at diff
      refine ⟨bh,op.1.1,op.1.2.1,l,hl,?_,?_,?_⟩ <;> unfold touches <;> grind
    exact (t.sub k uk).1.1 (small_iff.mp (one_third b h) _ _ col old))
  apply g.start t.sub t.slots t.act
  right
  refine ⟨force,fun i _ => t.one i,?_,.inl g.safe⟩
  rintro i ih ns (wi|eq)
  · exact t.two i (g.spread _ wi ns)
  subst i;exact two

#print axioms Returned.attack

end Three
end
end UT3.Kernel
