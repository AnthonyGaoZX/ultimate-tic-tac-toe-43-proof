import UT3.Kernel.FinalReturn

/-! Track the ordinary lower bounds on visits together with the stronger bound for an untouched field. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Center
open Prefix

variable {a b c d f i j k p q r : Sq} {m n : Nat} {T I W P M U S D : Sites} {v : Profile}
    {e w : Grid} {g : Option Sq} {B : Goal} {u : Board} {path : List Sq}


open Rim

structure Rich (u : Board) (a b : Sq) (T : Sites) : Prop where
  sound : Sound u a b
  extra : ∀ p, others a b p → T p → 3 ≤ charge u p

theorem Rich.move {x : Bool} (h : Rich u a b T) (leg : (i,j) ∈ u.moves)
    (within : x=true → i=a ∨ i=b) : Rich (u.play x (i,j)) a b T := by
  refine ⟨h.sound.move leg within,?_⟩
  intro p hp tp
  have c := cost_step leg x p
  have ne : ¬(p=i ∧ x) := by unfold others at hp;grind
  rw [ite_eq_right ne] at c
  exact Nat.le_trans (h.extra p hp tp) c

theorem Rich.delay (h : Rich u a b T)
    (strategy : Defend n (grid u) u.active (Delay a b T)) :
    ¬ Force (2*n+1) false u := by
  intro win
  obtain ⟨v,⟨l,hl,w⟩,ok⟩ := strategy _ (no_force_first win h.sound.over)
  apply ok l hl
  intro p hit
  have le := (w p hit).1
  by_cases pa : p=a
  · exact .inl pa
  by_cases pb : p=b
  · exact .inr (.inl pb)
  have z : others a b p := ⟨pa,pb⟩
  exact .inr (.inr ⟨z,Nat.le_trans (h.sound _ z) le,fun t => Nat.le_trans (h.extra _ z t) le⟩)

def LineOrOpen (u : Board) (a b k : Sq) :=
  1 ≤ charge u b ∨ ∃ l∈lines, ∀ p, touches l p → outer a b k p ∧ ¬grid u b p

structure Barrier (u : Board) (a b k : Sq) : Prop where
  bound : LineOrOpen u a b k
  first : digit (u.atF b) a = 2
  loop : digit (u.atF b) b = 2
  exit : grid u b k
  come : grid u k a
  back : grid u k b
  other : grid u a k

theorem Barrier.hit (s : Barrier u a b k) (leg : (i,j) ∈ u.moves)
    (notKey : j≠k) : LineOrOpen (u.play true (i,j)) a b k := by
  rcases s.bound with low|⟨l,hl,hit⟩
  · by_cases cost : 1 ≤ charge (u.play true (i,j)) b
    · exact .inl cost
    have existsL : ∃ l∈lines, ∀ p, touches l p → digit ((u.play true (i,j)).atF b) p = 1 := by
      apply Classical.byContradiction
      intro no
      apply cost
      apply no_local leg low
      intro l hl
      exact Classical.byContradiction fun bad => no ⟨l,hl,fun p h =>
        Classical.byContradiction fun fail => bad ⟨p,h,fail⟩⟩
    obtain ⟨l,hl,made⟩ := existsL
    refine .inr ⟨l,hl,?_⟩
    intro p hp
    have one := made _ hp
    have empty : ¬grid (u.play true (i,j)) b p :=
      fun e => by have := (grid_iff _ _ _).mp e;omega
    have free := (grid_iff _ _ _).mp s.exit
    have inHole := (grid_iff u i j).mp ((move_iff u i j).mp leg).2
    have aa := s.first
    have bb := s.loop
    rw [cells_after leg] at one
    simp only [color,↓reduceIte] at one
    exact ⟨by unfold outer others;grind,empty⟩
  refine .inr ⟨l,hl,?_⟩
  intro p hp
  rw [grid_play leg]
  exact ⟨(hit _ hp).1,fun h => (hit _ hp).2 h.1⟩

theorem Barrier.step (s : Barrier u a b k)
    (ik : i≠k) (z : others a b j) (notKey : j≠k)
    (leg : (i,j) ∈ u.moves) (o : (j,q) ∈ (u.play true (i,j)).moves) :
    Barrier ((u.play true (i,j)).play false (j,q)) a b k := by
  have bound : LineOrOpen ((u.play true (i,j)).play false (j,q)) a b k := by
    rcases s.hit leg notKey with low|⟨l,hl,hit⟩
    · have gain := cost_step o false b
      simp at gain
      exact .inl (by omega)
    refine .inr ⟨l,hl,?_⟩
    intro p hp
    rw [grid_play o]
    exact ⟨(hit _ hp).1,fun h => (hit _ hp).2 h.1⟩
  have first (p : Sq) (h : digit (u.atF b) p=2) :
      digit (((u.play true (i,j)).play false (j,q)).atF b) p = 2 := by
    rw [cells_after o,cells_after leg]
    have d := (grid_iff u i j).mp ((move_iff u i j).mp leg).2
    simp only [color,↓reduceIte]
    grind
  have keep (p r : Sq) (h : grid u p r) (ok : p=k ∨ r=k) (ne : j≠p) :
      grid ((u.play true (i,j)).play false (j,q)) p r := by
    rw [grid_play o,grid_play leg]
    exact ⟨⟨h,by grind⟩,by grind⟩
  exact ⟨bound,first _ s.first,first _ s.loop,keep _ _ s.exit (.inr rfl) z.2,
    keep _ _ s.come (.inl rfl) notKey,keep _ _ s.back (.inl rfl) notKey,
    keep _ _ s.other (.inr rfl) z.1⟩


end Center
end
end UT3.Kernel
