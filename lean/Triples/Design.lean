import Triples.Split

namespace Triples
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000

variable {Sq : Type} [Table Sq]
local notation "Sites" => SetV Sq
local notation "Profile" => ProfileV Sq
local notation "Grid" => GridV Sq
local notation "Goal" => GoalV Sq
local notation "Line" => Triple Sq
local notation "lines" => (Table.lines (V:=Sq))
local notation "Dim" => (Table.extra (V:=Sq) + 4)

def threshold (V : Type) [Table V] (m : Nat) :=
  min m (((Table.points (V:=V)).length-1)/2)

variable {a b i : Sq} {m : Nat}

theorem threshold_le (m : Nat) : threshold Sq m < Dim := by
  unfold threshold
  rw [Table.order,Nat.min_def]
  split <;> omega

theorem all_attacks (sts : Steiner Sq) (I : Independence Sq m) (a : Sq) :
    AttackPoint a (threshold Sq m) := by
  intro b ab
  obtain ⟨d,ln⟩ := sts a b ab
  refine ⟨d,ln,?_⟩
  intro T sub td ok
  have := pairing_off sts ln sub td ok
  have := I.2 T ok
  unfold threshold
  rw [Table.order,Nat.min_def]
  split <;> omega

theorem Relabel.onto {f : Sq → Sq} (R : Relabel f) (x : Sq) : ∃ y, f y=x := by
  have n := R.card (fun y => y=x)
  have e : size (fun y => y=x) = 1 := bit_unit x
  exact pick (S:=fun y => f y=x) (by omega)

theorem SplitsAt.pull {x y : Sq} {f : Sq → Sq} (w : SplitsAt y m)
    (full : Universal x) (rel : Relabel f) (fx : f x=y) : SplitsAt x m := by
  obtain ⟨b,d,ln,S,sub,sd,num,ok⟩ := w
  obtain ⟨c,fc⟩ := rel.onto b
  have xc : x≠c := fun eq => ln.1 (fx.symm.trans ((congrArg f eq).trans fc))
  obtain ⟨z,line⟩ := full c xc
  have target := rel.2 _ _ _ line
  rw [fx,fc] at target
  have fz := small_iff.mp (one_third y b) _ _ target ln
  refine ⟨c,z,line,fun i => S (f i),?_,by change S (f z); rw [fz]; exact sd,?_,rel.pull ok⟩
  · intro i hi
    obtain ⟨iy,ib⟩ := sub _ hi
    exact ⟨fun eq => iy ((congrArg f eq).trans fx),fun eq => ib ((congrArg f eq).trans fc)⟩
  exact Nat.le_trans num (Nat.le_of_eq (rel.card S).symm)

/- Pair the other points through one member of a maximum independent
set. When its size is strictly below the pairing bound, one pair
misses the set. Either end of that pair witnesses a split. -/
theorem one_split (sts : Steiner Sq) (I : Independence Sq m)
    (small : 2*m < Dim+4) : ∃ x : Sq, SplitsAt x m := by
  obtain ⟨S,ok,num⟩ := I.1
  have := I.two
  obtain ⟨i,si⟩ := pick (S:=S) (by omega)
  have line : ∃ x y : Sq, through i x y ∧ ¬S x ∧ ¬S y := by
    apply Classical.byContradiction
    intro miss
    let T := fun x => ¬S x ∨ x=i
    have bound := paired (S:=T) (sts i) (.inr rfl) (by
      intro x y ln tx ty
      have xi := ln.1
      have yi := ln.2.1
      exact miss ⟨x,y,ln,tx.resolve_right (Ne.symm xi),ty.resolve_right yi⟩)
    unfold T at bound
    rw [insert_eq (S:=fun z => ¬S z) (p:=i) (show ¬¬S i from fun no => no si)] at bound
    have comp := complement S
    omega
  obtain ⟨x,y,ln,nx,ny⟩ := line
  refine ⟨x,y,i,flip_last (swap_through ln),S,?_,si,Nat.le_of_eq num.symm,ok⟩
  exact fun j sj => ⟨fun eq => nx (eq ▸ sj),fun eq => ny (eq ▸ sj)⟩

theorem all_splits (sts : Steiner Sq) (sym : Transitive Sq)
    (I : Independence Sq m) : AllSplit Sq (threshold Sq m) := by
  by_cases small : 2*m ≤ Dim+2
  · obtain ⟨x,sp⟩ := one_split sts I (by omega)
    rw [show threshold Sq m = m by
      unfold threshold
      rw [Table.order,Nat.min_def]
      split <;> omega]
    intro a full
    obtain ⟨f,rel,fx⟩ := sym a x
    exact sp.pull full rel fx
  have := I.bound sts
  rw [show threshold Sq m = m-1 by
    unfold threshold
    rw [Table.order,Nat.min_def]
    split <;> omega]
  exact I.almost

/-- Winning time on every point-transitive Steiner triple system.
Here m is its independence number. Precisely the doubles attain the bound. -/
theorem design (sts : Steiner Sq) (sym : Transitive Sq) (I : Independence Sq m) :
    Exact Sq (deadline Sq (threshold Sq m)) ∧
    ∀ pair : Sq × Sq, first (deadline Sq (threshold Sq m)) pair ↔ pair.1=pair.2 := by
  obtain ⟨a,_⟩ := somePoint (Sq:=Sq)
  have small := threshold_le (Sq:=Sq) m
  have dim : threshold Sq m < (Table.points (V:=Sq)).length - 3 := by
    rw [Table.order]
    omega
  have unc := I.uncovered (by have := I.bound sts; omega)
  have defence := split_lower unc (all_splits sts sym I)
  have result := criterion (all_attacks sts I a) defence (Nat.le_of_lt dim)
  refine ⟨result.1,?_⟩
  rintro ⟨x,y⟩
  constructor
  · exact fun ok => (result.2.2 _ ok).1
  intro eq
  change x=y at eq
  subst y
  exact attains (all_attacks sts I x) (Nat.le_of_lt small)

#print axioms design

end
end Triples
