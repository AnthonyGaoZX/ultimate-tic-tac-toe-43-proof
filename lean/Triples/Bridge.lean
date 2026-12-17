import Triples.Charges
import Triples.Deviation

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

theorem grid_play {u : Board} {i j : Sq} (_leg : u.moves (i,j)) (x : Bool) :
    grid (u.play x (i,j)) = erase (grid u) i j := grid_play' _ _ _ _
theorem move_iff (u : Board) (i j : Sq) :
    u.moves (i,j) ↔ allows u.active i ∧ grid u i j := Iff.rfl

def Budget (b : Board) (n : Nat) (v : Profile) : Prop :=
  ∃ l ∈ lines, ∀ p, touches l p → charge b p ≤ v p ∧ v p ≤ n

theorem won_budget {b : Board} (w : b.Won true) (n : Nat) :
    Budget b n nilV := by
  obtain ⟨l,hl,all⟩ := w
  exact ⟨l,hl,fun p hp => by simp [charge,all p hp,nilV]⟩

theorem budget_pull {n : Nat} {b : Board} {i j : Sq} {v : Profile}
    (hm : b.moves (i,j)) (hv : Budget (b.play true (i,j)) n v) :
    Budget b (n+1) (add i v) := by
  obtain ⟨l,hl,hv⟩ := hv
  refine ⟨l,hl,?_⟩
  intro p hp
  have hv' := hv p hp
  have hk := cost_step hm true p
  simp only [and_true] at hk
  unfold add
  by_cases he : p=i <;> simp [he] at hk hv' ⊢ <;> omega

theorem budget_back {n : Nat} {b : Board} {i j : Sq} {v : Profile}
    (hm : b.moves (i,j)) (hv : Budget (b.play false (i,j)) n v) :
    Budget b n v := by
  obtain ⟨l,hl,hv⟩ := hv
  refine ⟨l,hl,?_⟩
  intro p hp
  have hv' := hv p hp
  have hk := cost_step hm false p
  simp only [Bool.false_eq_true,and_false,↓reduceIte,Nat.add_zero] at hk
  omega

theorem Race.mono {n : Nat} {e : Grid} {g : Option Sq} {P Q : Goal}
    (h : Race n e g P) (imp : ∀ v, P v → Q v) : Race n e g Q := by
  induction n generalizing e g P Q with
  | zero => exact imp _ h
  | succ n ih =>
    rw [Race] at h ⊢
    rcases h with h|⟨i,j,ha,hij,rest⟩
    · exact Or.inl (imp _ h)
    right
    exact ⟨i,j,ha,hij,fun e0 => imp _ (rest.1 e0), fun q r a m => ih (rest.2 q r a m) fun v => imp (add i v)⟩

theorem extract {n : Nat} {b : Board} (h : Force (2*n) true b) :
    Race n (grid b) b.active (Budget b n) := by
  induction n generalizing b with
  | zero =>
    rw [Race]
    exact won_budget h 0
  | succ n ih =>
    rw [Nat.mul_succ] at h
    rw [Race]
    by_cases hw : b.Won true
    · exact Or.inl (won_budget hw _)
    obtain ⟨i,j,ha,hg,hx⟩ := force_take h hw
    have hleg := (move_iff b i j).mpr ⟨ha,hg⟩
    right
    refine ⟨i,j,ha,hg,?_,?_⟩
    · intro en
      subst n
      apply budget_pull hleg
      exact won_budget (force_one hx) _
    rw [← grid_play hleg true, ← next_active]
    intro q r hq hr
    have leg := (move_iff _ q r).mpr ⟨hq,hr⟩
    rw [← grid_play leg false, ← next_active]
    by_cases w : (b.play true (i,j)).Won true
    · have done : shift (Budget b (n+1)) i nilV := budget_pull hleg (won_budget w n)
      cases n <;> rw [Race]
      · exact done
      · exact Or.inl done
    have next := ih (force_send hx w hq hr)
    exact next.mono fun _ good => budget_pull hleg (budget_back leg good)

variable {u : Position Sq} {n : Nat} {a b : Sq}

theorem no_force_first (h : Force (2*n+1) false u) (safe : ¬u.Won true) :
    Replies n (grid u) u.active (Budget u n) := by
  constructor
  · intro en
    subst n
    exact (safe (force_one h)).elim
  · intro i j ha hg
    have leg := (move_iff _ _ _).mpr ⟨ha,hg⟩
    have f := force_send h safe ha hg
    rw [← grid_play leg false, ← next_active]
    exact (extract f).mono fun _ yes => budget_back leg yes

theorem conflict (s : Defend n (grid u) u.active (safePair a b True (fun _ => True)))
    (costs : ∀ i, 1 ≤ charge u i)
    (outside : ∀ i, others a b i → 3 ≤ charge u i) :
    ¬ Force (2*n+1) false u := by
  intro win
  obtain ⟨v,⟨l,hl,w⟩,ok⟩ := s _ (no_force_first win (no_x_win costs))
  apply ok l hl
  intro i hi
  by_cases ia : i=a
  · exact .inl ⟨ia,trivial⟩
  by_cases ib : i=b
  · exact .inr (.inl ib)
  have := Nat.le_trans (outside _ ⟨ia,ib⟩) (w _ hi).1
  exact .inr (.inr ⟨⟨ia,ib⟩,by omega,fun _ => this⟩)


end
end Triples
