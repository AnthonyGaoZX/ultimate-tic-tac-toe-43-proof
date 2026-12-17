import Triples.Twin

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

def track (a : Sq) (P : Sites) (j : Sq) : Grid :=
  fun i k => ¬(i=a ∧ (k=a ∨ P k ∨ k=j)) ∧ ¬(P i ∧ k=a)
def away (a : Sq) (P : Sites) (j b : Sq) := erase (track a P j) j b
def after (a : Sq) (P : Sites) (j b g : Sq) := erase (away a P j b) b g

variable {a b j g : Sq} {P : SetV Sq} {A : Prop} {n : Nat}

theorem away_ok (ab : a≠b) (pa : ¬P a) (pj : ¬P j) (ja : j≠a)
    (reg : j=b → size P < (Dim+1)) (small : A → size P ≤ 1)
    (dest : (j=b ∧ g=a) ∨ (j≠b ∧ g=b)) :
    Twin (after a P j b g) a b g A (fun x => ¬P x ∧ x≠j) ∧
    credit (after a P j b g) a b + size P = (3*Dim+3) := by
  let e := after a P j b g
  let Z := others a b
  have ga : g=a ∨ g=b := by grind
  have sizeZ : size Z = (Dim+1) := num_others ab
  have fromA (i : Sq) (hi : Z i) : e i a ↔ ¬P i := by
    unfold Z others at hi
    unfold e after away erase track
    grind
  have fromB (i : Sq) (hi : Z i) : e i b ↔ i≠j := by
    unfold Z others at hi
    unfold e after away erase track
    grind
  have toA (i : Sq) (hi : Z i) : e a i ↔ ¬P i ∧ i≠j := by
    unfold Z others at hi
    unfold e after away erase track
    grind
  have toB (i : Sq) (hi : Z i) : e b i := by
    unfold Z others at hi
    unfold e after away erase track
    grind
  have za : size (fromZ e a b a) + size P = (Dim+1) + bit (P b) := by
    have part := partition Z P
    have first : size (fun i => Z i ∧ P i) = size (fun i => P i ∧ i≠b) := by
      apply size_eq
      unfold Z others
      grind
    have second : size (fun i => Z i ∧ ¬P i) = size (fromZ e a b a) := by
      apply size_eq
      intro i
      change (Z i ∧ ¬P i) ↔ Z i ∧ e i a
      grind
    have := size_decomp P b
    omega
  have zb : size (fromZ e a b b) + bit (j≠b) = (Dim+1) := by
    have eq : size (fromZ e a b b) = size (fun i => Z i ∧ i≠j) := by
      apply size_eq
      intro i
      change (Z i ∧ e i b) ↔ Z i ∧ i≠j
      grind
    have d := size_decomp Z j
    rw [show (Z j) = (j≠b) from propext (and_iff_right ja),sizeZ] at d
    rw [eq,d]
  have az : size (fromZ e a b a) = size (intoZ e a b a) + bit (g=b) := by
    have eq : size (intoZ e a b a) = size (fun i => fromZ e a b a i ∧ i≠j) := by
      apply size_eq
      intro i
      change (Z i ∧ e a i) ↔ (Z i ∧ e i a) ∧ i≠j
      grind
    have mem : fromZ e a b a j = (g=b) := by
      apply propext
      change (Z j ∧ e j a) ↔ g=b
      have := fromA j
      unfold Z others at *
      grind
    rw [eq,← mem,size_decomp]
  have bits : e a b ↔ ¬P b ∧ j≠b := by unfold e after away erase track; grind
  constructor
  · change Twin e a b g A (fun x => ¬P x ∧ x≠j)
    refine ⟨ab,ga,?_,?_,?_,?_,?_,az,?_,?_,?_⟩
    · simp [e,after,away,erase,track]
    · unfold e after away erase; grind
    · unfold e after away erase track
      grind
    · intro i k hi hk
      unfold others at hi hk
      unfold e after away erase track
      grind
    · intro i hi
      rw [bit_true (toB i hi),propext (fromA i hi),propext (fromB i hi),propext (toA i hi)]
      by_cases pi : P i <;> by_cases ij : i=j <;> simp [pi,ij,pj] <;> grind
    · by_cases jb : j=b
      · have := reg jb; omega
      exact size_pos (p:=j) ⟨⟨ja,jb⟩,(fromA j ⟨ja,jb⟩).mpr pj⟩
    · intro ok
      apply Nat.le_trans _ (small ok)
      apply size_mono
      intro i hi
      exact Classical.byContradiction (fun miss => hi.2 ((fromA i hi.1.1).mpr miss))
    · intro ok x ox bad live
      have px := (fromA x ox).mp live
      have xj : x=j := Classical.byContradiction fun q => bad ⟨px,q⟩
      have jb : j≠b := fun eq => ox.2 (xj.trans eq)
      have := small ok
      have := bit_le (P b)
      refine ⟨by grind,by omega,?_⟩
      intro y oy ne _
      exact (fromB _ oy).mpr (fun eq => ne (eq.trans xj.symm))
  · change credit e a b + size P = (3*Dim+3)
    unfold credit
    rw [propext bits]
    by_cases jb : j=b
    · have pb : ¬P b := jb ▸ pj
      simp [pb,jb] at za zb ⊢
      omega
    by_cases pb : P b <;> simp [pb,jb] at za zb ⊢ <;> omega

theorem deviation (ab : a≠b) (pa : ¬P a) (pj : ¬P j) (ja : j≠a)
    (reg : j=b → size P < (Dim+1)) (small : A → size P ≤ 1)
    (time : n+size P ≤ (3*Dim+3)) :
    Defend n (away a P j b) (aim (away a P j b) b) (safePair a b A (fun x => ¬P x ∧ x≠j)) := by
  let g := if j=b then a else b
  have dest : j=b ∧ g=a ∨ j≠b ∧ g=b := by unfold g; split <;> grind
  obtain ⟨s,cost⟩ := away_ok ab pa pj ja reg small dest
  intro B O
  have move : away a P j b b g := by unfold away erase track; grind
  exact s.holds (n:=n) (by omega) B (O.next move s.open)

def freeGrid : Grid := fun _ _ => True

def cleared (a b : Sq) : Grid := fun i j => others a b i ∨ others a b j

theorem offdiag_twin (ab : a≠b) {D : Sites} (sub : ∀ i, D i → others a b i) :
    Twin (clip (cleared a b) b D) a b a True (fun _ => True) ∧
    credit (clip (cleared a b) b D) a b + size D = (3*Dim+3) := by
  let e := clip (cleared a b) b D
  let Z := others a b
  have cnt : size Z = (Dim+1) := num_others ab
  have start : fromZ e a b a = Z := by
    funext i
    apply propext
    unfold fromZ e clip cleared Z others
    grind
  have stop : intoZ e a b a = Z := by
    funext i
    apply propext
    unfold intoZ e clip cleared Z others
    grind
  have no : ¬ e a b := by simp [e,clip,cleared,others]
  have sym : Sym e := by
    unfold Sym e clip cleared
    grind
  constructor
  · change Twin e a b a True (fun _ => True)
    refine ⟨ab,.inl rfl,?_,?_,sym _ _,?_,?_,?_,?_,?_,?_⟩
    · simp [e,clip,cleared,others]
    · simp [e,clip,cleared,others]
    · intro i j hi hj
      exact ⟨Or.inl hi,fun z => hi.2 z.1,fun z => hj.2 z.1⟩
    · intro i _
      rw [propext (sym a i),propext (sym b i)]
    · rw [start,stop,bit_false ab,Nat.add_zero]
    · rw [start,cnt]; omega
    · intro _
      have zero : size (extra e a b) = 0 := by
        apply size_zero
        rintro i ⟨⟨hi,_⟩,absent⟩
        have good : fromZ e a b a i := by rw [start]; exact hi
        exact absent good.2
      omega
    · intro _ x _ bad
      exact (bad trivial).elim
  · change credit e a b + size D = (3*Dim+3)
    have q := partition Z D
    have dx : size (fun i => Z i ∧ D i) = size D := by
      apply size_eq
      unfold Z
      grind
    have bx : size (fromZ e a b b) = size (fun i => Z i ∧ ¬D i) := by
      apply size_eq
      unfold fromZ e clip Z cleared others
      grind
    unfold credit
    rw [start,cnt,bit_false no]
    omega

/-- A non-double first move has its own short initial phase. -/
theorem offdiag (ab : a≠b) (time : n ≤ (3*Dim+4)) :
    Defend n (erase freeGrid a b) (aim (erase freeGrid a b) b)
      (safePair a b True (fun _ => True)) := by
  intro B O
  have move : erase freeGrid a b b b := by simp [erase,freeGrid,Ne.symm ab]
  have X := O.next move ⟨a,by simp [erase,freeGrid,ab,Ne.symm ab]⟩
  let G := edge (cleared a b) a a
  have eq : erase (erase freeGrid a b) b b = edge G b a := by
    apply grid_eq
    unfold erase freeGrid G edge cleared others
    grind
  rw [eq] at X
  have pp : ¬ G b b := by simp [G,edge,cleared,others,Ne.symm ab]
  have gone : ¬ G b a := by simp [G,edge,cleared,others,Ne.symm ab]
  have mirror : ∀ i, G b i → G i b := by unfold G edge cleared; grind
  rcases leave (Ne.symm ab) pp gone mirror X with ⟨v,hv,alone⟩|⟨D,sub,leq,tail⟩
  · refine ⟨v,hv,(noLine.pair a b).sub ?_⟩
    intro i hi
    by_cases ib : i=b
    · exact .inr ib
    have := alone i ib
    unfold pair
    grind
  have fresh : ∀ i, D i → others a b i := by
    unfold G edge cleared others at sub
    unfold others
    grind
  have same : clip G b D = edge (clip (cleared a b) b D) a a := by
    apply grid_eq
    unfold G clip edge
    grind
  rw [same] at tail
  obtain ⟨s,cost⟩ := offdiag_twin ab fresh
  have next := tail.here (r:=a) (.inr ⟨rfl,rfl⟩)
  rw [remove_edge s.aa] at next
  obtain ⟨x,hx⟩ := s.open
  rw [aim_open hx] at next
  obtain ⟨v,hv,safe⟩ := s.holds (n:=n-(size D+1)) (by omega) _ next
  refine ⟨inc b (size D+1) v,hv,?_⟩
  apply noLine.sub safe
  intro i
  unfold inc others
  split <;> grind


end
end Triples
