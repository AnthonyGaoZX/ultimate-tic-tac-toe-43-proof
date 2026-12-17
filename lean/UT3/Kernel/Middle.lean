import UT3.Kernel.Twin

/-! Departing after move 17. U is the set of unvisited outer labels. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical


def Mid (a b : Sq) (U : Sites) (v : Profile) : Prop :=
  noLine (fun i => (i=b ∧ 2 ≤ v i) ∨
    (others a b i ∧ 0 < v i ∧ (U i → 2 ≤ v i)))

def warm (a b c k : Sq) (U : Sites) : Sites :=
  fun i => outer a b c i ∧ (¬U i ∨ i=k)

def prevC (U : Sites) (c : Sq) (j : Nat) : Prop :=
  2 ≤ j ∨ (1 ≤ j ∧ ¬U c)

def suffix (k c b : Sq) (j d : Nat) (v : Profile) :=
  add k (inc c j (inc b (d+1) v))

variable {a b c k i : Sq} {U : Sites} {n r j d : Nat} {e : Grid} {P : Goal}

theorem mid_stop (a b : Sq) (U : Sites) : Mid a b U nilV :=
  (noLine.pair a b).sub (by simp [nilV])

theorem Mid.back {v : Profile} (uk : U k) (kb : k≠b) (h : Mid a b (without U k) v) :
    Mid a b U (add k v) := by
  apply noLine.sub h
  intro i
  unfold add without
  unfold others
  split <;> grind

theorem warm_count (dif : different a b c) (sub : ∀ i, U i → others a b i)
    (uk : U k) (spent : size U + r = 7) :
    size (warm a b c k U) + bit (¬ U c) = r + bit (k≠c) := by
  let Z := others a b
  let full := fun i => Z i ∧ ¬U i
  have count : size full = r := by
    have h := partition Z U
    have all : size (fun i => Z i ∧ U i) = size U := by
      apply size_eq; unfold Z; grind
    rw [all] at h
    have z : size Z = 7 := num_others dif.1
    unfold full
    omega
  have hc : Z c := ⟨Ne.symm dif.2.1,Ne.symm dif.2.2⟩
  have drop := size_decomp full c
  have ft : full c = (¬U c) := propext (and_iff_right hc)
  rw [ft,count] at drop
  by_cases key : k=c
  · have eq : size (warm a b c k U) = size (fun i => full i ∧ i≠c) := by
      apply size_eq
      unfold warm full Z outer
      grind
    rw [eq,bit_false (show ¬k≠c by simp [key])]
    omega
  · have eq : size (warm a b c k U) = size (fun i => (full i ∧ i≠c) ∨ i=k) := by
      apply size_eq
      have := sub k uk
      unfold warm full Z outer
      grind
    have absent : ¬(full k ∧ k≠c) := fun h => h.1.2 uk
    rw [eq,insert_eq (S:=fun i => full i ∧ i≠c) (p:=k) absent,bit_true key]
    omega

theorem warm_ready (diff : different a b c) (sub : ∀ i, U i → others a b i)
    (uk : U k) (spent : size U+r=7)
    (other : k≠c → 1≤j) (d : Nat) :
    Ready (outer a b c) (warm a b c k U) (1 ≤ d) (prevC U c j) (r+j+d) := by
  have h := warm_count diff sub uk spent
  have small := bit_le (k≠c)
  have cost : bit (k≠c) ≤ j := by
    by_cases ne : k≠c
    · rw [bit_true ne]; exact other ne
    rw [bit_false ne]
    omega
  constructor
  · exact fun i hi => hi.1
  · omega
  · rintro le ⟨pos,win⟩
    rcases win with h2|⟨j1,absent⟩
    · omega
    rw [bit_true absent] at h
    have lower : 1 ≤ r := by
      let Z := others a b
      have count : size (without Z c) = 6 := num_outer diff
      have us : size U ≤ size (without Z c) :=
        size_mono fun i hi => ⟨sub i hi,by grind⟩
      omega
    omega
  · intro le win
    rcases win with pos|h2|⟨j1,absent⟩
    · omega
    · omega
    rw [bit_true absent] at h
    omega

theorem from_last {v : Profile} (uk : U k) (kb : k≠b) (diff : different a b c)
    (zero : k=c → j=0)
    (last : Last (outer a b c) (warm a b c k U) b c (1≤d) (prevC U c j) v) :
    Mid a b U (suffix k c b j d v) := by
  apply noLine.sub last
  intro i hi
  have bc := diff.2.2
  unfold suffix add inc at hi
  by_cases ib : i=b
  · subst i
    left
    simp [bc,Ne.symm kb] at hi
    have no : ¬others a b b := by simp [others]
    grind
  by_cases ic : i=c
  · subst i
    right; left
    refine ⟨rfl,?_⟩
    unfold prevC
    by_cases kc : k=c
    · have := zero kc
      simp [ib,kc] at hi
      grind
    simp [ib,Ne.symm kc] at hi
    grind
  right; right
  unfold warm outer
  simp [ic,ib] at hi
  by_cases ik : i=k <;> simp [ik] at hi <;> grind

theorem mid_b (s : Arena e a b c) (sub : ∀ i, U i → others a b i)
    (uk : U k) (spent : size U+r=7) (zero : k=c → j=0) (other : k≠c → 1≤j)
    (cost : outlay e a b c + (r+j) = 12) (time : n + (r+j) ≤ 11)
    (play : Race n (edge e b a) (some b) (wait (shift P k) c j)) :
    ∃ v, P v ∧ Mid a b U v := by
  have kb := (sub k uk).2
  rcases finish_b s play with ⟨v,hv,alone⟩|⟨w,d,arena,_,count,leq,tail⟩
  · refine ⟨add k (inc c j v),hv,(noLine.pair b c).sub ?_⟩
    intro i hi
    by_cases ib : i=b
    · exact .inl ib
    by_cases ic : i=c
    · exact .inr ic
    have empty := alone i ib
    unfold add inc at hi
    by_cases ik : i=k <;> simp [ib,ic,ik] at hi <;> grind
  · have ready := warm_ready s.diff sub uk spent other d
    have len : outlay w a b c + (r+j+d) = 12 := by omega
    have remain : n-(d+1) + (r+j+d) ≤ 10 := by omega
    obtain ⟨v,hv,h⟩ := arena.toCore.last len remain ready _ tail
    exact ⟨suffix k c b j d v,hv,from_last uk kb s.diff zero h⟩

def corridor (e : Grid) (a b k c : Sq) :=
  edge (edge (edge e b a) k b) c k

theorem mid_c (s : Arena e a b c) (sub : ∀ i, U i → others a b i)
    (uk : U k) (spent : size U+r=7) (kc : k≠c)
    (missing : ¬e c k) (missing' : ¬e k b)
    (cost : outlay e a b c + r = 11) (time : n+r ≤ 11)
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
  exact mid_b (j:=size D+1) (s.clipRight D) sub uk spent (by grind)
    (by omega) (by omega) (by omega) next

end
end UT3.Kernel
