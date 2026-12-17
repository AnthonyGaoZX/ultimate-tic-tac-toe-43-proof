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

local notation "Board" => Position Sq
variable {p a b : Sq} {m h t : Nat}

theorem max_below (P : Nat → Prop) (base : P 0) (bound : Nat)
    (le : ∀ k, P k → k ≤ bound) : ∃ k, P k ∧ ∀ j, P j → j ≤ k := by
  induction bound with
  | zero => exact ⟨0,base,le⟩
  | succ n ih =>
    by_cases hit : P (n+1)
    · exact ⟨n+1,hit,le⟩
    apply ih
    intro j hj
    have ne : j≠n+1 := fun eq => hit (eq ▸ hj)
    have := le j hj
    omega

theorem independence_exists : ∃ h : Nat, Independence Sq h := by
  let P := fun h => ∃ S : Sites, noLine S ∧ size S = h
  have init : P 0 := ⟨fun _ => False,noLine.small (by rw [size_none]; omega),size_none⟩
  have le : ∀ k, P k → k ≤ Dim+3 := by
    rintro k ⟨T,_,rfl⟩
    exact size_bound T
  obtain ⟨m,yes,best⟩ := max_below P init _ le
  exact ⟨m,yes,fun T ok => best _ ⟨T,ok,rfl⟩⟩

/-- A two-point transversal exists precisely when an independent
set can have size at least n-2. -/
theorem uncovered_iff (I : Independence Sq m) :
    Uncovered Sq ↔ m ≤ (Table.points (V:=Sq)).length-3 := by
  rw [Table.order]
  refine ⟨?_,fun h => I.uncovered (by omega)⟩
  intro unc
  obtain ⟨S,cap,num⟩ := I.1
  have positive : 0 < size (fun x => ¬S x) := by
    obtain ⟨x,_⟩ := somePoint (Sq:=Sq)
    obtain ⟨y,ne⟩ := other x
    obtain ⟨l,hl,_⟩ := unc x y ne
    apply Classical.byContradiction
    intro h
    exact cap l hl fun i _ => Classical.byContradiction fun n =>
      h (size_pos (S:=fun i => ¬S i) (p:=i) n)
  obtain ⟨x,nx⟩ := pick positive
  have one := drop_eq (S:=fun i => ¬S i) (p:=x) nx
  have two : 0 < size (fun i => ¬S i ∧ i≠x) := by
    obtain ⟨y,xy⟩ := other x
    obtain ⟨l,hl,cover⟩ := unc x y xy
    apply Classical.byContradiction
    intro h
    exact cap l hl fun i hi => Classical.byContradiction fun n =>
      h (size_pos (S:=fun i => ¬S i ∧ i≠x) (p:=i) ⟨n,(cover i hi).1⟩)
  obtain ⟨y,ny,yx⟩ := pick two
  obtain ⟨l,hl,cover⟩ := unc x y (Ne.symm yx)
  have three : 0 < size (fun i => (¬S i ∧ i≠x) ∧ i≠y) := by
    apply Classical.byContradiction
    intro h
    exact cap l hl fun i hi => Classical.byContradiction fun n =>
      h (size_pos (S:=fun i => (¬S i ∧ i≠x) ∧ i≠y) (p:=i)
        ⟨⟨n,(cover i hi).1⟩,(cover i hi).2⟩)
  have := drop_eq (S:=fun i => ¬S i ∧ i≠x) (p:=y) ⟨ny,yx⟩
  have := complement S
  omega

def localIndex (p : Sq) (m : Nat) := if SplitsAt p m then m else m-1

theorem local_max (I : Independence Sq m) (full : Universal p) :
    SplitsAt p (localIndex p m) ∧ ¬SplitsAt p (localIndex p m+1) := by
  unfold localIndex
  split
  · rename_i yes
    refine ⟨yes,?_⟩
    rintro ⟨_,_,_,S,_,_,n,ok⟩
    exact Nat.not_le_of_gt n (I.2 S ok)
  rename_i no
  have := I.two
  rw [show m-1+1=m by omega]
  exact ⟨I.almost p full,no⟩

/-- The exact minimum deadline with a specified universal double.
The cutoff applies to every natural t, even those outside the range
of the independence criterion. -/
theorem fixed_double (I : Independence Sq m) (linesOpen : Uncovered Sq) (full : Universal a)
    (t : Nat) : first t (a,a) ↔ deadline Sq (localIndex a m) ≤ t := by
  let h := localIndex a m
  have exactSize := local_max I full
  obtain ⟨b,root⟩ := exactSize.1
  have ne := root.choose_spec.1.1
  have hl := linesOpen _ _ ne
  have limit : h ≤ Dim := root.bound hl
  have time : deadline Sq (localIndex a m) = 4*Dim+9+2*h := time_eq _
  constructor
  · intro win
    apply Nat.le_of_not_gt
    intro fast
    have slow := delay ne ⟨by omega,.inl ⟨limit,root⟩⟩ hl
    unfold first at win
    exact slow (win.more (by omega))
  intro large
  have yes := attains (split_upper full exactSize.2) limit
  unfold first at *
  exact yes.more (Nat.sub_le_sub_right large 1)

/-- Exact winning time and the entire set of optimal openings.
Both indices are evaluated on maximum independent sets of the
original line system. -/
theorem classification (linesOpen : Uncovered Sq) (full : Universal p) :
    ∃ m : Nat, Independence Sq m ∧ Exact Sq (deadline Sq (index Sq m)) ∧
      ∀ a b : Sq, first (deadline Sq (index Sq m)) (a,b) ↔
        a=b ∧ Universal a ∧ localIndex a m = index Sq m := by
  obtain ⟨m,I⟩ := independence_exists (Sq:=Sq)
  have limit := (uncovered_iff I).mp linesOpen
  have small : index Sq m ≤ (Table.points (V:=Sq)).length-3 := by
    unfold index; split <;> omega
  have exactTime := dichotomy I full limit
  refine ⟨m,I,exactTime,?_⟩
  intro a b
  constructor
  · intro win
    obtain ⟨eq,ux,_⟩ := (first_iff linesOpen small a b).mp win
    subst b
    have le := (fixed_double I linesOpen ux _).mp win
    have lower : index Sq m ≤ localIndex a m := by
      unfold index localIndex
      by_cases all : AllSplit Sq m
      · simp [all,all a ux]
      simp only [ite_eq_right all]
      split <;> omega
    rw [time_eq,time_eq] at le
    exact ⟨rfl,ux,by omega⟩
  rintro ⟨rfl,ux,num⟩
  exact (fixed_double I linesOpen ux _).mpr (by rw [num]; exact Nat.le_refl _)

#print axioms fixed_double
#print axioms classification

end
end Triples
