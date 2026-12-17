import Triples.Game
import Triples.Geometry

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
local notation "Limit" => (4 * Dim + 20)

/- Lower bounds on the number of new X marks needed for one field.
A field already owned by O is assigned a value above every deadline
used in the proof. -/
def missing (S : Sites) (l : Line) :=
  bit (¬ S l.1) + bit (¬ S l.2.1) + bit (¬ S l.2.2)
def near (S : Sites) (k : Nat) := ∃ l ∈ lines, missing S l ≤ k
def fee (S : Sites) :=
  if near S 0 then 0 else if near S 1 then 1 else if near S 2 then 2 else 3
def charge (u : Board) (i : Sq) :=
  if u.owner true i then 0 else if u.owner false i then Limit else fee (u.mark true i)

variable {S T : SetV Sq} {u : Position Sq} {a b i j p : Sq} {n : Nat}

theorem fee_small (S : Sites) : fee S ≤ 3 := by unfold fee; split <;> (try split) <;> (try split) <;> omega
theorem fee_ready (h : fee S < 3) : near S (fee S) := by
  unfold fee at h ⊢
  grind

theorem fee_bound {k : Nat} (h : near S k) : fee S ≤ k := by
  by_cases big : 3 ≤ k
  · exact Nat.le_trans (fee_small _) big
  have : k=0 ∨ k=1 ∨ k=2 := by omega
  rcases this with rfl|rfl|rfl <;> unfold fee <;> split <;> (try split) <;> (try split) <;> grind

theorem fee_win (h : HitLine S) : fee S = 0 := by
  obtain ⟨l,hl,all⟩ := h
  have z := (touch_three _).mp all
  exact Nat.eq_zero_of_le_zero (fee_bound ⟨l,hl,by simp [missing,z]⟩)

theorem miss_step (h : ∀ k, T k → S k ∨ k=j) (l : Line) (hl : l∈lines) :
    missing S l ≤ missing T l + 1 := by
  have weak (k) (other : k≠j) : bit (¬ S k) ≤ bit (¬ T k) := by
    have := h k
    unfold bit
    split <;> (try split) <;> (try split) <;> grind
  have diff := Table.three _ hl
  unfold different at diff
  unfold missing
  have := bit_le (¬ S l.1)
  have := bit_le (¬ S l.2.1)
  have := bit_le (¬ S l.2.2)
  by_cases e : l.1=j <;> by_cases f : l.2.1=j <;> by_cases g : l.2.2=j <;> grind

theorem fee_step (h : ∀ k, T k → S k ∨ k=j) : fee S ≤ fee T+1 := by
  by_cases low : fee T < 3
  · obtain ⟨l,hl,hc⟩ := fee_ready low
    exact fee_bound ⟨l,hl,Nat.le_trans (miss_step h l hl) (Nat.add_le_add_right hc _)⟩
  have := fee_small S
  omega

theorem fee_mono (h : ∀ k, T k → S k) : fee S ≤ fee T := by
  by_cases low : fee T < 3
  · obtain ⟨l,hl,hc⟩ := fee_ready low
    apply fee_bound
    refine ⟨l,hl,Nat.le_trans ?_ hc⟩
    have weak (i) : bit (¬ S i) ≤ bit (¬ T i) := by have := h i; unfold bit; split <;> (try split) <;> (try split) <;> grind
    exact Nat.add_le_add (Nat.add_le_add (weak _) (weak _)) (weak _)
  have := fee_small S
  omega

theorem cost_step (_leg : u.moves (i,j)) (x : Bool) (k : Sq) :
    charge u k ≤ charge (u.play x (i,j)) k + if k=i ∧ x=true then 1 else 0 := by
  let w := u.play x (i,j)
  have own : w.owner true k ↔ u.owner true k ∨
      (true=x ∧ k=i ∧ ¬u.owner false k ∧ HitLine (w.mark true k)) :=
    owner_after _ _ _ _ _ _
  have hold (h : u.owner false k) : w.owner false k :=
    (owner_after _ _ _ _ _ _).mpr (.inl h)
  have limit : fee (u.mark true k) ≤ 3 := fee_small _
  have step : fee (u.mark true k) ≤ fee (w.mark true k) + if k=i ∧ x=true then 1 else 0 := by
    split
    · apply fee_step (j:=j)
      intro p t
      rw [show w = _ from rfl,mark_after] at t
      grind
    · rw [Nat.add_zero]
      apply fee_mono
      intro p t
      rw [show w = _ from rfl,mark_after] at t
      grind
  change charge u k ≤ charge w k + _
  by_cases done : u.owner true k
  · simp [charge,done]
  by_cases closed : u.owner false k
  · have no : ¬ w.owner true k := by grind
    simp [charge,closed,done,no,hold closed]
  by_cases new : w.owner true k
  · have free := fee_win (((own.mp new).resolve_left done).2.2.2)
    rw [charge,charge,ite_eq_right done,ite_eq_right closed,ite_eq_left new]
    omega
  unfold charge
  rw [ite_eq_right done,ite_eq_right closed,ite_eq_right new]
  split <;> omega

theorem no_x_win (cost : ∀ i, 1 ≤ charge u i) : ¬u.Won true := by
  rintro ⟨l,_,win⟩
  have bad := cost l.1
  simp [charge,win _ (.inl rfl)] at bad

theorem own_if_line (_leg : u.moves (a,j)) (cost : 2 ≤ charge u a)
    (won : HitLine ((u.play false (a,j)).mark false a)) :
    charge (u.play false (a,j)) a = Limit := by
  have no : ¬ u.owner true a := by intro q; simp [charge,q] at cost
  have keep : ¬ (u.play false (a,j)).owner true a := by simp [owner_after,no]
  have own : (u.play false (a,j)).owner false a :=
    (owner_after _ _ _ _ _ _).mpr (.inr ⟨rfl,rfl,no,won⟩)
  simp [charge,keep,own]

theorem empty_charge (i : Sq) : charge empty i = 3 := by
  have never (t : Nat) (low : t < 3) : ¬near (fun _ : Sq => False) t := by
    rintro ⟨l,_,few⟩
    simp [missing] at few
    omega
  simp [charge,empty,fee,never 0 (by decide),never 1 (by decide),never 2 (by decide)]

end
end Triples
