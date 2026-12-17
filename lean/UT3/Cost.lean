import UT3.Tile

namespace UT3

def spotCost (z : Tile) (i : Sq) : Nat :=
  match digit z i with
  | 0 => 1
  | 1 => 0
  | _ => 32

def triple (v : Sq → Nat) (l : Line) : Nat := v l.1 + v l.2.1 + v l.2.2

def smallCost (z : Tile) : Nat :=
  if owner z = 1 then 0 else if owner z = 2 then 32
  else lines.foldl (fun n l => min n (triple (spotCost z) l)) 32

def costTable : Vector Nat 59049 := Vector.ofFn smallCost
opaque infoCost : { f : Tile → Nat // ∀ z, f z = smallCost z } :=
  ⟨fun z => costTable[z.val], by intro z; simp [costTable]⟩
def cost := infoCost.val

theorem one_cell (l : Line) (hl : l ∈ lines) (f : Sq) :
    (if l.1=f then 1 else 0) + (if l.2.1=f then 1 else 0) +
    (if l.2.2=f then 1 else 0) ≤ 1 := by
  have distinct : ∀ l ∈ lines, l.1 ≠ l.2.1 ∧ l.1 ≠ l.2.2 ∧ l.2.1 ≠ l.2.2 := by
    simp [lines] <;> decide
  obtain ⟨a,c,d⟩ := distinct l hl
  split <;> split <;> split <;> first | decide | grind

theorem owner_zero {z : Tile} (h : owner z = 1) : cost z = 0 := by
  rw [show cost z = smallCost z from infoCost.property z]; simp [smallCost, h]

/- A raw cost ignores the stored owner and only inspects the cells.
It is the minimum over the supplied lines, capped at the starting value. -/
def raw (z : Tile) (ls : List Line) (cap : Nat) : Nat :=
  ls.foldl (fun n l => min n (triple (spotCost z) l)) cap

theorem raw_cap (z : Tile) (ls : List Line) (n : Nat) : raw z ls n ≤ n := by
  induction ls generalizing n with
  | nil => exact Nat.le_refl _
  | cons l ls ih =>
    exact Nat.le_trans (ih _) (Nat.min_le_left _ _)

theorem raw_line {z : Tile} {ls : List Line} {l : Line} (n : Nat) (h : l ∈ ls) :
    raw z ls n ≤ triple (spotCost z) l := by
  induction ls generalizing n with
  | nil => contradiction
  | cons k ls ih =>
    rcases List.mem_cons.mp h with rfl | hl
    · exact Nat.le_trans (raw_cap z ls (min n (triple (spotCost z) l))) (Nat.min_le_right _ _)
    · exact ih _ hl

theorem raw_compare {z v : Tile} {d : Nat} (ls : List Line)
    (hp : ∀ l ∈ ls, triple (spotCost z) l ≤ triple (spotCost v) l + d)
    {a b : Nat} (hab : a ≤ b + d) : raw z ls a ≤ raw v ls b + d := by
  induction ls generalizing a b with
  | nil => exact hab
  | cons l ls ih =>
    have hl := hp l (by simp)
    apply ih (fun k hk => hp k (by simp [hk])) (a:=min a (triple (spotCost z) l))
        (b:=min b (triple (spotCost v) l))
    omega

theorem spot_step (z : Tile) (x : Bool) (j : Sq) (hj : j ∈ vacant z) (i : Sq) :
    spotCost z i ≤ spotCost (put z x j) i + (if i=j ∧ x then 1 else 0) := by
  unfold spotCost
  rw [(put_spec z x j hj).1 i]
  by_cases he : i=j
  · subst i
    cases x <;> simp [updateDigit,free_digit hj,color]
  · simp [updateDigit,he]

theorem raw_mark (z : Tile) (x : Bool) (j : Sq) (hj : j ∈ vacant z) :
    raw z lines 32 ≤ raw (put z x j) lines 32 + (if x then 1 else 0) := by
  apply raw_compare _ _ (by omega)
  intro l hl
  have h1 := spot_step z x j hj l.1
  have h2 := spot_step z x j hj l.2.1
  have h3 := spot_step z x j hj l.2.2
  have u := one_cell l hl j
  unfold triple
  cases x <;> simp only [Bool.false_eq_true, and_false, and_true, ↓reduceIte] at * <;> omega

theorem raw_won {z : Tile} (h : aligns (fun i => digit z i == 1) = true) :
    raw z lines 32 = 0 := by
  obtain ⟨⟨a,b,c⟩,hl,ha⟩ := List.any_eq_true.mp h
  have hn := raw_line (z:=z) 32 hl
  simp at ha
  simp [triple,spotCost,ha.1.1,ha.1.2,ha.2] at hn
  exact hn

theorem cost_mark (z : Tile) (x : Bool) (j : Sq) (hj : j ∈ vacant z) :
    cost z ≤ cost (put z x j) + (if x then 1 else 0) := by
  obtain ⟨hd,ho⟩ := put_spec z x j hj
  rw [show cost z = smallCost z from infoCost.property z,
      show cost (put z x j) = smallCost (put z x j) from infoCost.property _]
  by_cases old : owner z = 0
  · suffices aux : raw (put z x j) lines 32 ≤ smallCost (put z x j) by
      have h := Nat.le_trans (raw_mark z x j hj) (Nat.add_le_add_right aux (if x then 1 else 0))
      simpa [smallCost,old,raw] using h
    by_cases win : owner (put z x j) = 1
    · have hw : aligns (fun i => digit (put z x j) i == 1) = true := by
        rw [ho] at win
        simp [updatedOwner,old] at win
        split at win
        · rename_i ha
          simp only [hd]
          rw [← win]
          exact ha
        · contradiction
      rw [raw_won hw]
      exact Nat.zero_le _
    · by_cases o : owner (put z x j) = 2
      · simpa [smallCost,win,o] using raw_cap (put z x j) lines 32
      · simp [smallCost,win,o,raw]
  · have same : owner (put z x j) = owner z := by simp [ho,updatedOwner,old]
    have known : owner z = 1 ∨ owner z = 2 := by
      have t := z.isLt
      unfold owner at *
      omega
    rcases known with k|k <;> simp [smallCost,same,k]

end UT3
