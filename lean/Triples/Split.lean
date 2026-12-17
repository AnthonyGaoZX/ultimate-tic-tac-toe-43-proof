import Triples.Relabel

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

/-- Every pair of points misses at least one line. -/
def Uncovered (V : Type) [Table V] :=
  ∀ a b : V, a≠b → HitLine (others a b)

/-- Some independent set avoiding a separates the pair b,d through a. -/
def SplitsAt (a : Sq) (h : Nat) := ∃ b, Rooted a b h
def AllSplit (V : Type) [Table V] (h : Nat) :=
  ∀ a : V, Universal a → SplitsAt a h

variable {a b d p : Sq} {h m : Nat}

theorem split_lower (openLines : Uncovered Sq) (each : AllSplit Sq h) :
    Defenders Sq h := by
  intro x full
  obtain ⟨y,w⟩ := each x full
  obtain ⟨z,ln,rest⟩ := w
  exact ⟨y,ln.1,openLines x y ln.1,⟨z,ln,rest⟩⟩

theorem split_upper (full : Universal a) (stop : ¬SplitsAt a (h+1)) :
    AttackPoint a h := by
  intro x ax
  obtain ⟨y,ln⟩ := full _ ax
  refine ⟨y,ln,?_⟩
  intro T sub ty ok
  exact Nat.le_of_not_gt fun large => stop ⟨x,y,ln,T,sub,ty,large,ok⟩

theorem split_witness (stop : ¬AllSplit Sq h) : ∃ x : Sq, Universal x ∧ ¬SplitsAt x h := by
  apply Classical.byContradiction
  intro no
  exact stop fun x full => Classical.byContradiction fun z => no ⟨x,full,z⟩

theorem Rooted.bound (w : Rooted a b h) (ln : HitLine (others a b)) : h ≤ Dim := by
  obtain ⟨_,link,T,sub,_,num,ok⟩ := w
  obtain ⟨l,hl,hit⟩ := ln
  have some : ∃ i, others a b i ∧ ¬T i := by
    apply Classical.byContradiction
    intro no
    exact ok l hl fun i hi => Classical.byContradiction fun t => no ⟨i,hit i hi,t⟩
  obtain ⟨i,zi,nt⟩ := some
  have bound : size T ≤ size (fun j => others a b j ∧ j≠i) :=
    size_mono fun j tj => ⟨sub j tj,fun eq => nt (eq ▸ tj)⟩
  have := drop_eq zi
  have := num_others link.1
  omega

/-- All openings up to and including the deadline 6n-9. -/
theorem first_iff (openLines : Uncovered Sq)
    (limit : h ≤ (Table.points (V:=Sq)).length - 3) (x y : Sq) :
    first (deadline Sq h) (x,y) ↔ x=y ∧ Universal x ∧ ¬SplitsAt x (h+1) := by
  rw [Table.order] at limit
  constructor
  · intro play
    have early : Force (2*(3*Dim+4)+1) false (empty.play true (x,y)) := by
      unfold first at play
      rw [time_eq] at play
      exact play.more (by omega)
    have eq : x=y := Classical.byContradiction fun ne => non_double ne early
    subst y
    have full : Universal x := by
      apply Classical.byContradiction
      intro bad
      obtain ⟨b,ab,apart⟩ := not_universal bad
      rw [show 3*Dim+4=2*Dim+3+(Dim+1) by omega] at early
      exact delay ab ⟨Nat.le_refl _,.inr apart⟩ (openLines _ _ ab) early
    refine ⟨rfl,full,?_⟩
    rintro ⟨b,root⟩
    have bound := root.bound (openLines x b root.choose_spec.1.1)
    obtain ⟨d,ln,rest⟩ := root
    have slow := delay (h:=h+1) ln.1 ⟨by omega,.inl ⟨bound,d,ln,rest⟩⟩ (openLines x b ln.1)
    unfold first at play
    rw [time_eq] at play
    exact slow (play.more (by omega))
  rintro ⟨rfl,full,no⟩
  exact attains (split_upper full no) (by omega)


/-- Before ply 6n-9 (inclusive), a certificate of delay is one
rooted independent set for each universal point. -/
theorem threshold_iff (openLines : Uncovered Sq)
    (limit : h ≤ (Table.points (V:=Sq)).length - 3) :
    Force (deadline Sq h) true (empty : Board) ↔ ¬ AllSplit Sq (h+1) := by
  constructor
  · intro win all
    have t := time_eq (Sq:=Sq) h
    rw [t] at win
    rw [show 4*Dim+9+2*h = (4*Dim+8+2*h)+1 by omega] at win
    obtain ⟨x,y,_,_,play⟩ := force_take win (empty_safe true)
    have after : first (deadline Sq h) (x,y) := by
      unfold first
      rw [t,show 4*Dim+9+2*h-1=4*Dim+8+2*h by omega]
      exact play
    obtain ⟨_,univ,stop⟩ := (first_iff openLines limit x y).mp after
    exact stop (all _ univ)
  intro no
  obtain ⟨x,full,stop⟩ := split_witness no
  rw [Table.order] at limit
  exact upper (split_upper full stop) (by omega)

/-- The existence of a universal point is necessary and sufficient for
a forced win through 6n-9 when the lines have no two-point cover. -/
theorem fast_iff (openLines : Uncovered Sq) :
    Force (6*(Table.points (V:=Sq)).length-9) true (empty : Board) ↔
    ∃ a : Sq, Universal a := by
  have eq : 6*(Table.points (V:=Sq)).length-9 = deadline Sq Dim := by
    rw [time_eq,Table.order]
    omega
  rw [eq,threshold_iff openLines (by rw [Table.order]; omega)]
  constructor
  · intro no
    obtain ⟨a,full,_⟩ := split_witness no
    exact ⟨a,full⟩
  rintro ⟨a,full⟩ all
  obtain ⟨b,w⟩ := all _ full
  have := w.bound (openLines a b w.choose_spec.1.1)
  omega

#print axioms threshold_iff
#print axioms fast_iff

/-- At the last threshold passed by each universal point the
game value is determined, without any symmetry assumption. -/
theorem split_formula (openLines : Uncovered Sq) (each : AllSplit Sq h)
    (stop : ¬AllSplit Sq (h+1)) (limit : h ≤ (Table.points (V:=Sq)).length - 3) :
    Exact Sq (deadline Sq h) := by
  obtain ⟨x,full,no⟩ := split_witness stop
  exact (criterion (split_upper full no) (split_lower openLines each) limit).1

theorem Independence.uncovered (I : Independence Sq m) (limit : m ≤ Dim) :
    Uncovered Sq := by
  intro x y xy
  apply Classical.byContradiction
  intro bad
  have none : noLine (others x y) := fun l hl all => bad ⟨l,hl,all⟩
  have small := I.2 _ none
  rw [num_others xy] at small
  omega

theorem Independence.stop (I : Independence Sq m) (existsFull : Universal p) :
    ¬AllSplit Sq (m+1) := by
  intro each
  obtain ⟨_,_,_,T,_,_,num,ok⟩ := each p existsFull
  exact Nat.not_le_of_gt num (I.2 T ok)

/- A maximum independent set either misses one end of a pair
through the given universal point or can be made to do so by
deleting one point. -/
theorem Independence.almost (I : Independence Sq m) : AllSplit Sq (m-1) := by
  intro x full
  obtain ⟨S,free,num⟩ := I.1
  have bound := I.two
  have loss := drop_le S x
  obtain ⟨y,sy,yx⟩ := pick (S:=fun y => S y ∧ y≠x) (by omega)
  obtain ⟨z,ln⟩ := full _ (Ne.symm yx)
  by_cases sx : S x
  · have nz := free.excludes ln sx sy
    refine ⟨z,y,flip_last ln,fun i => S i ∧ i≠x,?_,⟨sy,yx⟩,by omega,free.sub fun _ h => h.1⟩
    exact fun i h => ⟨h.2,fun eq => nz (eq ▸ h.1)⟩
  have loss' := drop_le S z
  refine ⟨z,y,flip_last ln,fun i => S i ∧ i≠z,?_,⟨sy,Ne.symm ln.2.2.1⟩,
    by omega,free.sub fun _ h => h.1⟩
  exact fun i h => ⟨fun eq => sx (eq ▸ h.1),h.2⟩

def index (V : Type) [Table V] (m : Nat) := if AllSplit V m then m else m-1

/-- For every partial Steiner triple system of independence number m
with a universal point and no two-point transversal, the answer is one
of two consecutive odd numbers. -/
theorem dichotomy (I : Independence Sq m) (existsFull : Universal p)
    (limit : m ≤ (Table.points (V:=Sq)).length - 3) :
    Exact Sq (deadline Sq (index Sq m)) := by
  have openLines := I.uncovered (by rw [Table.order] at limit; omega)
  unfold index
  split
  · rename_i yes
    exact split_formula openLines yes (I.stop existsFull) limit
  rename_i no
  have step := I.two
  exact split_formula openLines I.almost (by rw [show m-1+1=m by omega]; exact no) (by omega)

#print axioms dichotomy
#print axioms first_iff

end
end Triples
