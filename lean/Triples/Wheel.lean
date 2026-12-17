import Triples.Pivot
import Triples.Bonus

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

def wheel (a b : Sq) (U : Sites) : Grid :=
  fun i j => (others a b i ∧ others a b j) ∨ (i=b ∧ U j) ∨ (j=b ∧ U i)

variable {a b c p : Sq} {U F : SetV Sq} {n : Nat} {A I : Prop} {P : GoalV Sq}

theorem rim_small (diff : different a b c) (sub : ∀ i, U i → outer a b c i)
    (small : size U ≤ 1) (line : through a b c) (fresh : F c) (time : n ≤ Dim+2) :
    Secure n (wheel a b U) none (safePair a b A F) := by
  let T := others a b
  have width : size T = Dim+1 := num_others diff.1
  have pool : Pool (wheel a b U) T T :=
    ⟨by omega,fun _ h => h,fun _ _ x y => .inl ⟨x,y⟩,fun _ _ x y => .inl ⟨x,y⟩⟩
  have nb : ¬U b := fun q => (sub _ q).1.2 rfl
  have out (y x : Sq) (ny : ¬T y) (arc : wheel a b U y x) : y=b ∧ U x := by
    rcases arc with h|h|h
    · exact (ny h.1).elim
    · exact h
    exact (ny (sub y h.2).1).elim
  have pendant : Pendant (wheel a b U) T := by
    intro y x ny arc
    obtain ⟨rfl,ux⟩ := out y x ny arc
    constructor
    · intro r h
      have u : U r := by unfold wheel at h; unfold T others at ny; unfold others at h; grind
      exact small_iff.mp small r x u ux
    intro z w nz q
    obtain ⟨zy,uw⟩ := out _ _ nz q
    exact ⟨zy,small_iff.mp small w x uw ux⟩
  intro B play
  obtain ⟨v,hv,p,cap⟩ := bonus_clique pool pendant
    (fun i j ni e => (sub _ (out _ _ ni e).2).1) (by omega : n ≤ size T+1) _ play
  refine ⟨v,hv,?_⟩
  by_cases danger : through a b p
  · have pc := small_iff.mp (one_third a b) p c danger line
    subst p
    apply (noLine.pair a b).sub
    rintro i (yes|eq|⟨_,twice,more⟩)
    · exact .inl yes.1
    · exact .inr eq
    have := cap i
    by_cases ic : i=c
    · subst i
      have := more fresh
      simp at *
      omega
    rw [bit_false ic] at this
    omega
  apply (noLine.three danger).sub
  rintro i (yes|eq|⟨_,twice,_⟩)
  · exact .inl yes.1
  · exact .inr (.inl eq)
  right
  right
  apply Classical.byContradiction
  intro ne
  have v1 := cap i
  rw [bit_false ne] at v1
  omega

theorem rim_wait (diff : different a b c) (sub : ∀ i, U i → outer a b c i)
    (small : size U ≤ 1) (line : through a b c) (fresh : F c) (time : n ≤ (Dim+2) + bit I) :
    Secure n (links (wheel a b U) a b I) (aim (links (wheel a b U) a b I) a)
      (safePair a b A F) := by
  have ab := diff.1
  have na : ¬U a := fun z => (sub a z).1.1 rfl
  have dead : emptyRow (wheel a b U) a := by
    unfold emptyRow wheel others
    grind
  by_cases h : I
  · have eq : links (wheel a b U) a b I = edge (edge (wheel a b U) b a) a b := by
      apply grid_eq
      unfold links edge
      grind
    rw [eq]
    let z := wheel a b U
    have no1 : ¬ z b a := by unfold z wheel others; grind
    have no2 : ¬edge z b a a b := by
      have gone : ¬z a b := dead b
      unfold edge
      grind
    rw [bit_true h] at time
    intro B race
    cases n with
    | zero => exact ⟨nilV,race,safePair.zero _ _ _⟩
    | succ n =>
      have openA : edge (edge z b a) a b a b := Or.inr ⟨rfl,rfl⟩
      rw [aim_open openA] at race
      rcases race.at with stop|⟨j,hj,reply⟩
      · exact ⟨nilV,stop,safePair.zero _ _ _⟩
      have jb : j=b := by
        have nj := dead j
        unfold edge at hj
        grind
      subst j
      rw [remove_edge no2] at reply
      have jump := reply.here (r:=a) (.inr ⟨rfl,rfl⟩)
      rw [remove_edge no1,aim_empty dead] at jump
      obtain ⟨v,hv,ok⟩ := rim_small (A:=A) diff sub small line fresh (by omega : n≤(Dim+2)) _ jump
      exact ⟨add a v,hv,ok.add (.inl rfl)⟩
  · have eq : links (wheel a b U) a b I = wheel a b U := by
      apply grid_eq
      simp [links,h]
    rw [bit_false h] at time
    rw [eq,aim_empty dead]
    exact rim_small diff sub small line fresh time

theorem rim (diff : different a b c) (sub : ∀ i, U i → outer a b c i)
    (small : A → size U ≤ 1) (fresh : A → F c)
    (time : n ≤ Dim+1+size U+bit I) :
    Defend n (edge (links (wheel a b U) a b I) c a)
      (aim (edge (links (wheel a b U) a b I) c a) c) (safePair a b A F) := by
  have ab := diff.1
  have ac := diff.2.1
  have bc := diff.2.2
  have na : ¬U a := fun z => (sub _ z).1.1 rfl
  have nb : ¬U b := fun z => (sub _ z).1.2 rfl
  have nc : ¬U c := fun z => (sub _ z).2 rfl
  by_cases danger : A ∧ through a b c
  · intro B reply
    have no : ¬links (wheel a b U) a b I c a := by
      unfold links wheel others
      grind
    have start := reply.here (r:=a) (Or.inr ⟨rfl,rfl⟩)
    rw [remove_edge no] at start
    have s := small danger.1
    exact rim_wait diff sub s danger.2 (fresh danger.1) (by omega) B start
  have ok : noLine (allowed a b c A) := by
    by_cases aok : A
    · exact (noLine.three (a:=a) (b:=b) (c:=c) (fun t => danger ⟨aok,t⟩)).sub
        (by unfold allowed trio; grind)
    · exact (noLine.pair b c).sub (by unfold allowed pair; grind)
  let e := erase (wheel a b U) c c
  have core : Arena e a b c := by
    apply Arena.make diff
    · unfold Sym e erase wheel
      grind
    · unfold emptyRow e erase wheel others
      grind
    · unfold e erase wheel others
      grind
    · simp [e,erase]
    · intro i j hi hj
      exact ⟨.inl ⟨hi.1,hj.1⟩,fun h => hi.2 h.1⟩
  have missing : ¬e b c := by
    unfold e erase wheel others
    grind
  have count : outlay e a b c = size U + Dim := by
    rw [core.tickets]
    have row : size (e b) = size U := by
      apply size_eq
      unfold e erase wheel others
      grind
    have rest' : supply e (outer a b c) c = size (outer a b c) := by
      apply size_eq
      unfold e erase wheel outer others
      grind
    rw [row,rest',core.width]
  have eq : edge (links (wheel a b U) a b I) c a =
      edge (edge (links e a b I) c a) c c := by
    apply grid_eq
    unfold edge links e erase wheel others
    grind
  rw [eq]
  exact diversion core missing (by omega) ok


end
end Triples
