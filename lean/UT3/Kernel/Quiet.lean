import UT3.Kernel.Intercept

/-! Reserve the third point of a line when the other hub does not yet belong to X. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Center
open Prefix

variable {a b c d f i j k p q r : Sq} {m n : Nat} {T I W P M U S D : Sites} {v : Profile}
    {e w : Grid} {g : Option Sq} {B : Goal} {u : Board} {path : List Sq}


def Quiet (a b : Sq) (v : Profile) : Prop :=
  noLine (fun i => i=a ∨ i=b ∧ 1 ≤ v i ∨ others a b i ∧ 2 ≤ v i)

theorem Quiet.zero (a b : Sq) : Quiet a b nilV :=
  (noLine.pair a b).sub (by simp [nilV,pair])

theorem Quiet.alone (hold : Alone k v) : Quiet a b v := by
  apply (noLine.pair a k).sub
  intro i hi
  by_cases ne : i=k
  · exact .inr ne
  have := hold i ne
  unfold pair
  grind

theorem Quiet.weaken (h : safePair a b True v) : Quiet a b v :=
  noLine.sub h (by grind)

theorem Quiet.add (h : Quiet a b v) : Quiet a b (UT3.Kernel.add a v) := by
  apply noLine.sub h
  intro i
  by_cases e : i=a
  · exact fun _ => .inl e
  rw [add_other e]
  exact id

theorem protect (core : Core e (outer a b k) b k) (diff : different a b k)
    (dead : emptyRow e a) (gone : ¬e k k)
    (count : n ≤ supply e (outer a b k) b + supply e (outer a b k) k + 1) :
    Defend n (edge (edge e k a) k k) (aim (edge (edge e k a) k k) k) (Quiet a b) := by
  intro B O
  have ka := Ne.symm diff.2.1
  have bk := diff.2.2
  have used : ¬edge e k a k k := by unfold edge; grind
  have start := O.next (r:=k) (.inr ⟨rfl,rfl⟩) ⟨a,.inl (.inr ⟨rfl,rfl⟩),by grind⟩
  rw [remove_edge used] at start
  have empty : ¬e k a := fun z => dead k ((core.sym _ _).mp z)
  rcases leave ka gone empty (fun i => (core.sym _ _).mp) start with
    ⟨v,hv,alone⟩|⟨D,sub,leq,tail⟩
  · exact ⟨v,hv,Quiet.alone alone⟩
  let W := outer a b k
  let w := clip e k D
  have same : emptyRow w a := fun i hi => dead i hi.1
  rw [aim_empty same] at tail
  have h : Core w W b k := by
    refine ⟨bk,core.nb,core.nc,core.six,?_,fun i j he => core.cover _ _ he.1,?_⟩
    · intro i j
      have := core.sym i j
      unfold w clip
      grind
    intro i j hi hj
    exact ⟨core.full _ _ hi hj,fun z => hi.2 z.1,fun z => hj.2 z.1⟩
  have left : supply w W b = supply e W b := by
    apply size_eq
    unfold w clip W outer
    grind
  have right : supply e W k ≤ supply w W k + size D := by
    have rem := diff_bound (fun i => e k i ∧ W i) D
    have small : size (fun i => (e k i ∧ W i) ∧ ¬D i) ≤ supply w W k := by
      apply size_mono
      unfold w clip W outer
      grind
    unfold supply at *
    omega
  have time : n-(size D+1) ≤ supply w W b + supply w W k := by
    change n ≤ supply e W b + supply e W k + 1 at count
    omega
  obtain ⟨p,hp,haz⟩ := choose_outside (S:=W) (T:=through a k) (by
    have := h.six
    have := one_third a k
    omega)
  obtain ⟨v,hv,trim⟩ := h.direct_all hp time _ tail
  refine ⟨inc k (size D+1) v,hv,(noLine.three haz).sub ?_⟩
  intro i hi
  by_cases eq : i=p
  · exact .inr (.inr eq)
  by_cases ik : i=k
  · exact .inr (.inl ik)
  rw [inc_other ik] at hi
  have vi := trim i eq
  have nb : ¬without W p b := fun z => core.nb z.1
  unfold trio
  grind

#print axioms protect

def island (a b : Sq) (T : Sites) : Grid := fun i j =>
  wheel a b (others a b) i j ∨ i=a ∧ T j ∨ j=a ∧ T i

theorem lone (ab : a≠b) (small : ∀ i, T i → others a b i)
    (pos : 0<size T) (limit : n≤13+size T) :
    Secure n (island a b T) (some a) (Quiet a b) := by
  induction n generalizing T with
  | zero => exact fun _ h => ⟨nilV,h,Quiet.zero _ _⟩
  | succ n ih =>
    intro B play
    rcases play.at with stop|⟨k,taken,reply⟩
    · exact ⟨nilV,stop,Quiet.zero _ _⟩
    have na : ¬ T a := fun z => (small _ z).1 rfl
    have tk : T k := by unfold island wheel others at taken; grind
    have ka := (small k tk).1
    have kb := (small k tk).2
    have cost := Attack.drop tk
    by_cases left : 0 < size (without T k)
    · have back : erase (island a b T) a k k a :=
        ⟨.inr (.inr ⟨rfl,tk⟩), by grind⟩
      have eq : erase (erase (island a b T) a k) k a = island a b (without T k) := by
        apply grid_eq
        unfold erase island wheel others without
        grind
      have next := reply.here back
      obtain ⟨r,tr⟩ := pick left
      have openA : island a b (without T k) a r := .inr (.inl ⟨rfl,tr⟩)
      rw [eq,aim_open openA] at next
      obtain ⟨v,hv,safe⟩ := ih (fun _ h => small _ h.1) left (by omega) _ next
      exact ⟨add a v,hv,safe.add⟩
    let e := erase (wheel a b (others a b)) k k
    have only (i) : T i ↔ i=k := by
      have u : size T ≤ 1 := by omega
      exact ⟨fun h => small_iff.mp u i k h tk,fun x => x.symm ▸ tk⟩
    have eq : erase (island a b T) a k = edge (edge e k a) k k := by
      apply grid_eq
      intro i j
      have := only i
      have := only j
      unfold island e wheel others erase edge
      grind
    have diff : different a b k := ⟨ab,Ne.symm ka,Ne.symm kb⟩
    have core : Core e (outer a b k) b k := by
      refine ⟨Ne.symm kb,by simp [outer,others],by simp [outer],num_outer diff,?_,?_,?_⟩
      · unfold Sym e erase wheel others; grind
      · unfold e erase wheel outer others; grind
      unfold e erase wheel outer others; grind
    have dead : emptyRow e a := by unfold emptyRow e erase wheel others;grind
    have h1 : supply e (outer a b k) b = 6 := by
      rw [← core.six]
      apply size_eq
      unfold e erase wheel outer others
      grind
    have h2 : supply e (outer a b k) k = 6 := by
      rw [← core.six]
      apply size_eq
      unfold e erase wheel outer others
      grind
    rw [eq] at reply
    obtain ⟨v,hv,safe⟩ := protect (n:=n) core diff dead (by simp [e,erase]) (by omega) _ reply
    exact ⟨add a v,hv,safe.add⟩

theorem self (ab : a≠b) (pa : ¬P a) (pb : ¬P b)
    (small : size P<7) (limit : n+size P ≤ 20) :
    Defend n (away a P b b) (aim (away a P b b) b) (Quiet a b) := by
  intro B reply
  have ba : away a P b b b a := by unfold away erase track;grind
  let T : Sites := fun i => others a b i ∧ ¬P i
  have len : size T + size P = 7 := by
    have q := partition (others a b) P
    have sub : size (fun i => others a b i ∧ P i) = size P := by
      apply size_eq
      unfold others
      grind
    unfold T
    rw [num_others ab] at q
    omega
  have eq : erase (away a P b b) b a = island a b T := by
    apply grid_eq
    unfold away erase track island wheel T others
    grind
  have play := reply.here ba
  obtain ⟨r,tr⟩ := pick (S:=T) (by omega)
  have openA : island a b T a r := .inr (.inl ⟨rfl,tr⟩)
  rw [eq,aim_open openA] at play
  exact lone ab (fun _ h => h.1) (by omega) (by omega) _ play

#print axioms self

end Center
end
end UT3.Kernel
