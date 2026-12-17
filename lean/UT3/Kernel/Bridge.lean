import UT3.Kernel.Route

/-! Every actual forced win also forces enough visits in the routing game. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical


def grid (b : Board) : Grid := fun i j => j ∈ vacant (b.atF i)

theorem all_sq : ∀ p : Sq, p ∈ squares := by decide

theorem grid_iff (b : Board) (i j : Sq) : grid b i j ↔ digit (b.atF i) j=0 := by
  simp [grid,vacant_eq,holes,all_sq]

theorem grid_play {b : Board} {i j : Sq} (h : (i,j) ∈ b.moves) (x : Bool) :
    grid (b.play x (i,j)) = erase (grid b) i j := by
  apply grid_eq
  intro k m
  rw [grid_iff, cells_after h]
  simp only [erase, grid_iff]
  cases x <;> simp [color] <;> split <;> grind

theorem next_active (b : Board) (x : Bool) (i j : Sq) :
    (b.play x (i,j)).active = aim (grid (b.play x (i,j))) j := by
  generalize eq : b.play x (i,j) = u
  have key : u.active = if (vacant (u.atF j)).isEmpty then none else some j := by
    rw [← eq]
    rfl
  have emp : emptyRow (grid u) j ↔ vacant (u.atF j) = [] := by
    unfold emptyRow grid
    cases vacant (u.atF j) with
    | nil => simp
    | cons a as => simp; exact ⟨a,by simp⟩
  rw [key]
  simp [aim,emp]

theorem move_iff (b : Board) (i j : Sq) :
    (i,j) ∈ b.moves ↔ allows b.active i ∧ grid b i j := by
  have eq : i ∈ b.fields ↔ allows b.active i := by
    unfold Board.fields allows
    cases b.active <;> simp [all_sq,eq_comm]
  simp [Board.moves,grid,eq]

theorem force_take {n : Nat} {b : Board} (h : Force (n+1) true b)
    (safe : ¬ b.won true = true) :
    ∃ i j, allows b.active i ∧ grid b i j ∧ Force n false (b.play true (i,j)) := by
  rw [Force] at h
  have s := (h.resolve_left safe).2.2
  simp only [↓reduceIte] at s
  obtain ⟨⟨i,j⟩,hm,hw⟩ := s
  exact ⟨i,j,((move_iff b i j).mp hm).1, ((move_iff b i j).mp hm).2, hw⟩

theorem force_send {n : Nat} {b : Board} (h : Force (n+1) false b)
    (safe : ¬ b.won true = true) {i j : Sq}
    (ha : allows b.active i) (leg : grid b i j) :
    Force n true (b.play false (i,j)) := by
  rw [Force] at h
  exact (h.resolve_left safe).2.2 (i,j) ((move_iff b i j).mpr ⟨ha,leg⟩)

def Budget (b : Board) (n : Nat) (v : Profile) : Prop :=
  ∃ l ∈ lines, ∀ p, touches l p → charge b p ≤ v p ∧ v p ≤ n

theorem won_budget {b : Board} (w : b.won true = true) (n : Nat) :
    Budget b n nilV := by
  obtain ⟨l,hl,zero⟩ := won_cost w
  refine ⟨l,hl,?_⟩
  unfold triple at zero
  intro p hp
  unfold nilV
  rcases hp with rfl|rfl|rfl <;> omega

theorem budget_pull {n : Nat} {b : Board} {i j : Sq} {v : Profile}
    (hm : (i,j) ∈ b.moves) (hv : Budget (b.play true (i,j)) n v) :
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
    (hm : (i,j) ∈ b.moves) (hv : Budget (b.play false (i,j)) n v) :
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
    by_cases hw : b.won true = true
    · exact Or.inl (won_budget hw _)
    obtain ⟨i,j,ha,hg,hx⟩ := force_take h hw
    have hleg := (move_iff b i j).mpr ⟨ha,hg⟩
    right
    refine ⟨i,j,ha,hg,?_,?_⟩
    · intro en
      subst n
      apply budget_pull hleg
      obtain ⟨l,hl,z⟩ := hx.afford
      refine ⟨l,hl,?_⟩
      simp [quota,triple] at z
      intro p hp
      rcases hp with rfl|rfl|rfl <;> unfold nilV <;> omega
    rw [← grid_play hleg true, ← next_active]
    intro q r hq hr
    have leg := (move_iff _ q r).mpr ⟨hq,hr⟩
    rw [← grid_play leg false, ← next_active]
    by_cases w : (b.play true (i,j)).won true = true
    · have done : shift (Budget b (n+1)) i nilV := budget_pull hleg (won_budget w n)
      cases n <;> rw [Race]
      · exact done
      · exact Or.inl done
    have next := ih (force_send hx w hq hr)
    exact next.mono fun _ good => budget_pull hleg (budget_back leg good)

end
end UT3.Kernel
