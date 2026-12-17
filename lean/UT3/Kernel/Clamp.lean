import UT3.Kernel.Panel

/-! Opposite b,h. Either win both fields with four exits or use one of two additional exits in h. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Three
open Guard Late

variable {a b c d f g h i j k p q r t x y z : Sq} {m n l : Nat} {Z U W S T R V L : Sites}
    {v : Profile} {e w : Grid} {B : Goal} {u : Board} {z' : Tile} {o : Option Sq} {turn : Bool}


open Shift Attack Prefix

theorem Returned.band (t : Returned u b h U) (sub : ∀ i, S i → ordinary b h i)
    (winH : Far.lineOf (plus S b)) : Band u h S := by
  have onS (j : Sq) (sj : S j) : grid u h j := by
    rw [t.left.2]
    exact sub _ sj
  have high : Band u h S := by
    obtain ⟨l,hl,ok⟩ := winH
    refine ⟨t.high,l,hl,?_⟩
    intro i hi
    rcases ok i hi with si|rfl
    · exact .inr ⟨si,onS i si⟩
    exact .inl t.first
  exact high

theorem Returned.press (t : Returned u b h U) (g : Layout h b (ordinary b h) S)
    (op : Opposite b h) (high : HighMark u h S) (winB : Far.lineOf (plus S 4)) :
    Pressure u h b S ∧ 2 ≤ charge u b := by
  have bh : b≠h := Ne.symm t.hb.2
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
    refine ⟨⟨l,hl,by unfold trio at all ⊢;grind⟩,t.mid,high,low,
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
  exact ⟨force,two⟩

theorem Returned.waitOne (t : Returned u b h U) (g : Selection b h U S)
    (op : Opposite b h) (winH : ∀ k, ordinary b h k → ¬S k → Far.lineOf (plus (plus S k) b))
    (winB : Far.lineOf (plus S 4)) : ¬Force (2*(5+size U)) false u := by
  let V := rest2 (ordinary b h) S
  have num : size V = 2 := g.toLayout.two
  obtain ⟨i,vi⟩ := pick (S:=V) (by omega)
  have sub : size (without V i)+1=2 := (drop_eq vi).trans num
  obtain ⟨j,vj,ji⟩ := pick (S:=without V i) (by omega)
  have band (k : Sq) (vk : V k) : Band u h (plus S k) := by
    apply t.band _ (winH k vk.1 vk.2)
    rintro x (sx|rfl)
    · exact g.sub _ sx
    exact vk.1
  obtain ⟨force,two⟩ := t.press g.toLayout op (.inr ⟨j,i,ji,band j vj,band i vi⟩) winB
  apply g.start t.sub t.slots t.act
  right
  refine ⟨force,fun i _ => t.one i,?_,.inl g.safe⟩
  rintro i ih ns (wi|eq)
  · exact t.two i (g.spread _ wi ns)
  subst i;exact two


theorem Returned.delayWin (t : Returned u b h U) (g : Layout h b (ordinary b h) S)
    (op : Opposite b h) (winH : Far.lineOf (plus S b)) (winB : Far.lineOf (plus S 4))
    (spread : ∀ i, ordinary b h i → ¬S i → U i) (sp : S p) (gone : ¬U p)
    (later : noLine S) (early : noLine (plus (without S p) h)) :
    ¬Force (2*(5+size U)) false u := by
  let W := ordinary b h
  have s : Screen h b W W S U W p :=
    ⟨Fresh.whole ⟨g,t.sub,fun _ v => v⟩ (fun _ r => ⟨spread _ r.1 r.2,r.1⟩),gone,g.sub _ sp⟩
  have high := t.band g.sub winH
  obtain ⟨force,two⟩ := t.press g op (.inl high) winB
  have watch : Watch u h b W W S p := by
    refine ⟨⟨⟨g,sp,early,later⟩,g.nb,fun i _ => t.one i,?_,?_,.inl high⟩,.inr ⟨force,two⟩⟩
    · rintro i ns (wi|rfl)
      · exact .inl (t.two i (spread i wi ns))
      exact .inl two
    intro i si empty
    rw [t.slots] at empty
    exact (empty (.inr (.inl ⟨rfl,g.sub _ si⟩))).elim
  exact s.guard watch (by unfold W;rw [g.six];omega) t.slots
    (t.act.trans (by rw [t.slots]))

#print axioms Returned.delayWin
#print axioms Returned.waitOne

end Three
end
end UT3.Kernel
