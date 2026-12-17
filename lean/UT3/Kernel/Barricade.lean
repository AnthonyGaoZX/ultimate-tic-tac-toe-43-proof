import UT3.Kernel.Shield

/-! The centre and a pair of opposite corners intersect every local line. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Center
open Prefix

variable {a b c d f i j k p q r : Sq} {m n : Nat} {T I W P M U S D : Sites} {v : Profile}
    {e w : Grid} {g : Option Sq} {B : Goal} {u : Board} {path : List Sq}


def Stops (a b k : Sq) := ∀ l ∈ lines, touches l a ∨ touches l b ∨ touches l k

def Sound (u : Board) (a b : Sq) : Prop := ∀ i, others a b i → 2 ≤ charge u i

theorem Sound.over (h : Sound u a b) : ¬ u.won true = true := by
  intro win
  obtain ⟨l,hl,t⟩ := won_cost win
  apply noLine.pair a b l hl
  intro i hi
  apply Classical.byContradiction
  intro miss
  have h2 := h i (by unfold pair at miss; unfold others; grind)
  unfold triple at t
  rcases hi with rfl|rfl|rfl <;> omega

theorem Sound.move {x : Bool} (h : Sound u a b) (leg : (i,j) ∈ u.moves)
    (within : x=true → i=a ∨ i=b) : Sound (u.play x (i,j)) a b := by
  intro p hp
  have c := cost_step leg x p
  have ne : ¬(p=i ∧ x) := by unfold others at hp;grind
  rw [ite_eq_right ne] at c
  exact Nat.le_trans (h p hp) c

theorem Sound.noX (h : Sound u a b) (s : Secure n (grid u) u.active (safePair a b True)) :
    ¬ Force (2*n) true u := by
  intro win
  obtain ⟨v,⟨l,hl,w⟩,ok⟩ := s _ (extract win)
  apply ok l hl
  intro i hi
  have le := (w i hi).1
  by_cases ia : i=a
  · exact .inl ⟨ia,trivial⟩
  by_cases ib : i=b
  · exact .inr (.inl ib)
  exact .inr (.inr ⟨⟨ia,ib⟩,Nat.le_trans (h i ⟨ia,ib⟩) le⟩)

theorem Sound.noO (h : Sound u a b) (s : Defend n (grid u) u.active (safePair a b True)) :
    ¬ Force (2*n+1) false u := by
  intro win
  obtain ⟨v,⟨l,hl,w⟩,ok⟩ := s _ (no_force_first win h.over)
  apply ok l hl
  intro i hi
  have le := (w i hi).1
  by_cases ia : i=a
  · exact .inl ⟨ia,trivial⟩
  by_cases ib : i=b
  · exact .inr (.inl ib)
  exact .inr (.inr ⟨⟨ia,ib⟩,Nat.le_trans (h i ⟨ia,ib⟩) le⟩)

theorem Sound.quiet (h : Sound u a b) (low : 1≤charge u b)
    (s : Defend n (grid u) u.active (Quiet a b)) :
    ¬ Force (2*n+1) false u := by
  intro win
  obtain ⟨v,⟨l,hl,w⟩,ok⟩ := s _ (no_force_first win h.over)
  apply ok l hl
  intro i hi
  have le := (w i hi).1
  by_cases ia : i=a
  · exact .inl ia
  by_cases ib : i=b
  · subst i; exact .inr (.inl ⟨rfl,Nat.le_trans low le⟩)
  exact .inr (.inr ⟨⟨ia,ib⟩,Nat.le_trans (h i ⟨ia,ib⟩) le⟩)

theorem raw_pos {z : Tile} {ls : List Line} (h : ∀ l ∈ ls, 1 ≤ triple (spotCost z) l)
    (low : 1≤n) : 1 ≤ raw z ls n := by
  induction ls generalizing n with
  | nil => exact low
  | cons l ls ih =>
    have c := h l (by simp)
    exact ih (fun t ht => h _ (by simp [ht])) (by omega : 1≤min n (triple (spotCost z) l))

theorem no_local (leg : (i,j) ∈ u.moves) (low : 1≤charge u b)
    (clear : ∀ l∈lines, ∃ p, touches l p ∧ digit ((u.play true (i,j)).atF b) p ≠ 1) :
    1 ≤ charge (u.play true (i,j)) b := by
  by_cases eq : b=i
  · subst i
    let y := (u.play true (b,j)).atF b
    have no : aligns (fun p => digit y p == 1) ≠ true := by
      intro win
      obtain ⟨l,hl,t⟩ := List.any_eq_true.mp win
      obtain ⟨p,hp,c⟩ := clear _ hl
      apply c
      change digit y p = 1
      simp at t
      unfold touches at hp
      grind
    have old : owner (u.atF b) ≠ 1 := by
      intro bad
      have := owner_zero bad
      unfold charge at low
      omega
    have fresh : owner y ≠1 := by
      have hy : y = put (u.atF b) true j := by simp [y,Board.atF,Board.play]
      have spec := put_spec (u.atF b) true j (legal_parts leg).2
      rw [hy,spec.2]
      have line : aligns (fun i => updateDigit (u.atF b) true j i == 1) ≠ true := by
        rw [hy] at no
        simpa only [spec.1] using no
      simp [updatedOwner,color,line]
      split <;> grind
    have ok : 1 ≤ raw y lines 32 := by
      apply raw_pos _ (by decide)
      intro l hl
      obtain ⟨p,hp,c⟩ := clear _ hl
      have s : 1≤spotCost y p := by
        change digit y p ≠ 1 at c
        unfold spotCost
        split <;> omega
      unfold triple
      rcases hp with rfl|rfl|rfl <;> omega
    change 1 ≤ cost y
    rw [show cost y = smallCost y from infoCost.property _]
    simp only [smallCost,fresh,↓reduceIte]
    split
    · decide
    exact ok
  have h := cost_step leg true b
  simp [eq] at h
  omega

structure Guard (u : Board) (a b k : Sq) : Prop where
  low : 1 ≤ charge u b
  first : digit (u.atF b) a = 2
  loop : digit (u.atF b) b = 2
  exit : grid u b k
  come : grid u k a
  back : grid u k b
  other : grid u a k

theorem Guard.retain (s : Guard u a b k) (stop : Stops a b k)
    (leg : (i,j) ∈ u.moves) (notKey : j≠k) : 1 ≤ charge (u.play true (i,j)) b := by
  apply no_local leg s.low
  intro l hl
  have free := (grid_iff _ _ _).mp s.exit
  have inHole := (grid_iff u i j).mp ((move_iff u i j).mp leg).2
  have aa := s.first
  have bb := s.loop
  rcases stop l hl with x|x|x
  · refine ⟨a,x,?_⟩
    rw [cells_after leg]
    simp only [color,↓reduceIte]
    grind
  · refine ⟨b,x,?_⟩
    rw [cells_after leg]
    simp only [color,↓reduceIte]
    grind
  refine ⟨k,x,?_⟩
  rw [cells_after leg]
  simp [Ne.symm notKey,free]

theorem Guard.step (s : Guard u a b k) (stop : Stops a b k)
    (ik : i≠k) (z : others a b j) (notKey : j≠k)
    (leg : (i,j) ∈ u.moves) (o : (j,q) ∈ (u.play true (i,j)).moves) :
    Guard ((u.play true (i,j)).play false (j,q)) a b k := by
  have low := s.retain stop leg notKey
  have gain := cost_step o false b
  simp at gain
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
  exact ⟨by omega,first _ s.first,first _ s.loop,keep _ _ s.exit (.inr rfl) z.2,
    keep _ _ s.come (.inl rfl) notKey,keep _ _ s.back (.inl rfl) notKey,
    keep _ _ s.other (.inr rfl) z.1⟩

#print axioms Guard.step

end Center
end
end UT3.Kernel
