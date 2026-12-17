import Triples.Loop
import Triples.Contain
import Triples.Bridge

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
def Hit (a b : Sq) (v : Profile) :=
  noLine (fun i => i=b ∨ (others a b i ∧ 2 ≤ v i))

def expand (P : Sites) (j : Sq) : Sites := fun i => P i ∨ i=j

variable {a b c j k : Sq} {P : SetV Sq} {n : Nat}

theorem ample_clique {T : Sites} (h : size T = (Dim+1)) (time : n≤(Dim+1)) :
    Ample n (clique T) T (fun _ => False) := by
  constructor
  · omega
  · intro p hp
    have d := drop_eq hp
    obtain ⟨q,hq,ne⟩ := pick (S:=fun i => T i ∧ i≠p) (by omega)
    exact ⟨⟨hp,hp⟩,q,ne,hp,hq⟩
  · intro i
    by_cases hi : T i
    · left
      have eq : supply (clique T) T i = size T := by
        apply size_eq
        simp [clique,hi]
      omega
    · right
      exact fun _ e => (hi e.1).elim

/-- X goes back to a full a on the last exit. -/
theorem last_back (ab : a≠b) (time : n≤2*Dim+2) :
    Defend n (edge (wheel a b (others a b)) b b) none (Hit a b) := by
  let Z := others a b
  let e := wheel a b Z
  have num : size Z = (Dim+1) := num_others ab
  have used : ¬e b b := by simp [e,wheel,Z,others]
  have sym : ∀ i, e b i ↔ e i b := by unfold e wheel; grind
  have len : size (e b) = (Dim+1) := by
    have eq : e b = Z := by funext i; apply propext; simp [e,wheel,Z,others]
    rw [eq,num]
  intro P O
  have play := O.2 b b (allows_free _) (.inr ⟨rfl,rfl⟩)
  rw [remove_edge used] at play
  rcases lock used sym play with ⟨v,hv,alone⟩|⟨_,tail⟩
  · refine ⟨v,hv,(noLine.pair a b).sub ?_⟩
    intro i hi
    by_cases eq : i=b
    · exact Or.inr eq
    have := alone i eq
    unfold pair
    grind
  have eq : strip e b = clique Z := by
    apply grid_eq
    unfold strip e wheel clique Z others
    grind
  rw [len,eq] at tail
  obtain ⟨v,hv,x,cap⟩ := (ample_clique (n:=n-(Dim+1)) num (by omega)).spread _ tail
  refine ⟨inc b (Dim+1) v,hv,(noLine.pair a b).sub ?_⟩
  intro i hi
  by_cases ib : i=b
  · exact Or.inr ib
  have small := (cap i (by simp)).1
  rw [inc_other ib] at hi
  unfold pair
  grind

def Reserved (a b j : Sq) (P : Sites) : Prop :=
  (∀ i, P i → others a b i) ∧ j≠a ∧ ¬P j ∧ (j=b → P=others a b)

theorem choose_next (ab : a≠b) (sub : ∀ i, P i → others a b i) :
    ∃ k, Reserved a b k P := by
  by_cases done : P = others a b
  · subst P
    exact ⟨b,fun _ h => h,Ne.symm ab,by simp [others],fun _ => rfl⟩
  obtain ⟨k,hi,nk⟩ : ∃ k, others a b k ∧ ¬P k := by
    apply Classical.byContradiction
    intro no
    apply done
    funext k
    apply propext
    exact ⟨sub k,fun hk => Classical.byContradiction fun z => no ⟨k,hk,z⟩⟩
  exact ⟨k,sub,hi.1,nk,fun eq => (hi.2 eq).elim⟩


end
end Triples
