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
def Mid (a b : Sq) (U : Sites) (v : Profile) : Prop :=
  noLine (fun i => (i=b ∧ 2 ≤ v i) ∨
    (others a b i ∧ 0 < v i ∧ (U i → 2 ≤ v i)))

def suffix (k c b : Sq) (j d : Nat) (v : Profile) :=
  add k (inc c j (inc b (d+1) v))

variable {a b c k i : Sq} {U : SetV Sq} {n r j d : Nat} {e : GridV Sq} {P : GoalV Sq}

theorem mid_stop (a b : Sq) (U : Sites) : Mid a b U nilV :=
  (noLine.pair a b).sub (by simp [nilV])

theorem Mid.back {v : Profile} (uk : U k) (kb : k≠b) (h : Mid a b (without U k) v) :
    Mid a b U (add k v) := by
  apply noLine.sub h
  intro i
  unfold add without
  unfold others
  split <;> grind

theorem mid_b (s : Arena e a b c) (sub : ∀ i, U i → others a b i)
    (uk : U k) (linked : ∀ i, e b i → U i ∧ i≠k)
    (miss : ¬e c k) (time : n ≤ outlay e a b c + 1)
    (play : Race n (edge e b a) (some b) (wait (shift P k) c j)) :
    ∃ v, P v ∧ Mid a b U v := by
  have kb := (sub k uk).2
  rcases finish_b s play with ⟨v,hv,alone⟩|⟨w,d,arena,_,thin,count,leq,tail⟩
  · refine ⟨add k (inc c j v),hv,(noLine.pair b c).sub ?_⟩
    intro i hi
    by_cases ib : i=b
    · exact .inl ib
    by_cases ic : i=c
    · exact .inr ic
    have empty := alone i ib
    unfold add inc at hi
    by_cases ik : i=k <;> simp [ib,ic,ik] at hi <;> grind
  · have roomy : 3 < size (outer a b c) := by rw [arena.width]; omega
    have short : n-(d+1) ≤ outlay w a b c := by omega
    let ban := fun x => through b c x ∨ x=k
    have bound : size ban ≤ 2 := by
      have := union_bound (through b c) (fun x => x=k)
      have := one_third b c
      have : size (fun x => x=k) = 1 := bit_unit k
      unfold ban
      omega
    obtain ⟨p,hp,avoid⟩ := choose_outside (S:=outer a b c) (T:=ban) (by omega)
    have spare (bc : w b c) : ∃ i, outer a b c i ∧ i≠p ∧ ¬w b i ∧ ¬w c i :=
      ⟨k,⟨sub k uk,Ne.symm (linked c (thin _ _ bc)).2⟩,
        fun eq => avoid (.inr eq.symm),fun h => (linked k (thin _ _ h)).2 rfl,
        fun h => miss (thin _ _ h)⟩
    have safe : ¬ through b c p := fun z => avoid (.inl z)
    obtain ⟨v,hv,h⟩ := arena.toCore.focus hp short spare _ tail
    refine ⟨suffix k c b j d v,hv,(noLine.three safe).sub ?_⟩
    intro i hi
    by_cases ib : i=b
    · exact .inl ib
    by_cases ic : i=c
    · exact .inr (.inl ic)
    right; right
    apply Classical.byContradiction
    intro ne
    have bound : 0 < v i → v i ≤ 1 ∧ U i ∧ i≠k := by
      intro pos
      have q := h i ne pos
      exact ⟨q.1,linked i (thin _ _ q.2.2.1)⟩
    unfold suffix add inc at hi
    by_cases ik : i=k <;> simp [ik,ib,ic] at hi <;> grind

def corridor (e : Grid) (a b k c : Sq) :=
  edge (edge (edge e b a) k b) c k

theorem mid_c (s : Arena e a b c) (sub : ∀ i, U i → others a b i)
    (uk : U k) (linked : ∀ i, e b i → U i ∧ i≠k) (kc : k≠c)
    (missing : ¬e c k) (missing' : ¬e k b)
    (time : n ≤ outlay e a b c + 2)
    (play : Race n (corridor e a b k c) (some c) (shift P k)) :
    ∃ v, P v ∧ Mid a b U v := by
  have kb := (sub k uk).2
  have cb := Ne.symm s.ne
  let F := edge (edge e b a) k b
  have used : ¬ F c c := by
    have := s.cc
    unfold F edge
    grind
  have gone : ¬ F c k := by unfold F edge; grind
  have mirror : ∀ i, F c i → F i c := by
    intro i
    have := s.sym c i
    unfold F edge
    grind
  rcases leave (Ne.symm kc) used gone mirror play with ⟨v,hv,alone⟩|⟨D,subD,leq,tail⟩
  · refine ⟨add k v,hv,(noLine.pair c k).sub ?_⟩
    intro i hi
    by_cases ic : i=c
    · exact .inl ic
    by_cases ik : i=k
    · exact .inr ik
    rw [add_other ik,alone i ic] at hi
    grind
  have core : ∀ i, D i → e c i := by unfold F edge at subD; grind
  have same : clip F c D = edge (edge (clip e c D) b a) k b := by
    have ca := s.diff.2.1
    apply grid_eq
    unfold F edge clip
    grind
  rw [same] at tail
  have kb' : ¬ edge (clip e c D) b a k b := by unfold edge clip; grind
  have next := tail.next (r:=b) (.inr ⟨rfl,rfl⟩)
    ⟨a,.inl (.inr ⟨rfl,rfl⟩),by grind⟩
  rw [remove_edge kb'] at next
  have amount := s.countRight core
  exact mid_b (j:=size D+1) (s.clipRight D) sub uk (fun i h => linked i h.1)
    (fun h => missing h.1) (by omega) next

end
end Triples
