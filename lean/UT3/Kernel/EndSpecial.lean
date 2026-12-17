import UT3.Kernel.Duel

/-! The second special exit fixes the next board. If this exit is bd then X is sent to d, and only dd can preserve the bound. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Late
open Prefix Shift Guard Attack

variable {a b c d f i j k p q r : Sq} {m n : Nat} {T I W R P M U S D : Sites} {v : Profile}
    {e w : Grid} {g : Option Sq} {B : Goal} {u : Board} {path : List Sq}

theorem guardSet (op : Opposite b d) (su : ∀ i, U i → ordinary b d i)
    (large : 4 ≤ size U) (no : ¬ReadyLine b d U) :
    ∃ S, Layout d b (ordinary b d) S ∧ noLine (plus S d) ∧
      ∀ i, ordinary b d i → ¬U i → S i := by
  let W := ordinary b d
  let H : Sites := fun i => W i ∧ ¬U i
  have small : size H ≤ 2 := by
    have eq : size (fun i => W i ∧ U i) = size U := size_eq (by unfold W;grind)
    have p := partition W U
    have six : size W=6 := op.ordinary6
    unfold H
    omega
  by_cases hot : 0 < size H
  · obtain ⟨p,hp⟩ := pick hot
    have left : size (without H p) ≤ 1 := by
      have := drop_eq hp
      unfold without
      omega
    by_cases two : 0 < size (without H p)
    · obtain ⟨q,hq⟩ := pick two
      have line : ¬through p q d := by
        rintro ⟨pq,dp,dq,l,hl,lp,lq,ld⟩
        apply no
        refine ⟨l,hl,?_⟩
        intro i hi
        have cls : i=p ∨ i=q ∨ i=d := by unfold touches at lp lq ld hi;grind
        rcases cls with e|e|e
        · subst i; exact .inr hp
        · subst i; exact .inr hq.1
        exact .inl e
      obtain ⟨S,g,safe,sp,sq⟩ := pair4 op hp.1 hq.1.1 line
      refine ⟨S,g,safe,?_⟩
      intro i wi ni
      by_cases same : i=p
      · exact same.symm ▸ sp
      have iq := small_iff.mp left i q ⟨⟨wi,ni⟩,same⟩ hq
      exact iq.symm ▸ sq
    obtain ⟨S,g,safe,sp⟩ := one4 op hp.1
    refine ⟨S,g,safe,?_⟩
    intro i wi ni
    by_cases same : i=p
    · exact same.symm ▸ sp
    exact (two (size_pos (S:=without H p) (p:=i) ⟨⟨wi,ni⟩,same⟩)).elim
  obtain ⟨q,hq⟩ := pick (S:=W) (by unfold W;rw [op.ordinary6];decide)
  obtain ⟨S,g,safe,_⟩ := one4 op hq
  exact ⟨S,g,safe,fun i wi ni => (hot (size_pos (S:=H) (p:=i) ⟨wi,ni⟩)).elim⟩

theorem Once.layout (h : Once u b d a U) : grid (u.play false (b,a)) = wheel 4 b U := by
  have sub := h.sub
  have s := h.special
  have bd := h.op.1.2.2
  have fd := h.op.1.2.1
  have fb := h.op.1.1
  rw [grid_play h.second.1,h.slots]
  apply grid_eq
  unfold ordinary outer others at sub
  unfold pair at s
  have na : ¬U a := by grind
  have nb : ¬U b := by grind
  unfold beforeSecond fans edge erase wheel ordinary outer others
  grind

theorem Once.block (h : Once u b d a U) (low : 4 ≤ size U) (no : ¬ReadyLine b d U) :
    ¬ Force (2*(4+size U)+1) false (pairPlay u b a d d) := by
  obtain ⟨S,g,ok,s⟩ := guardSet h.op h.sub low no
  have six := h.op.ordinary6
  exact h.second.2.2.delay (by omega) (by omega) g ok s (by omega)

theorem Once.endgame (h : Once u b d a U)
    (book : Setup u b d U S) (sa : S a) (one : size S=1)
    (low : 4 ≤ size U) (no : ¬ReadyLine b d U) :
    Best (u.play false (b,a)) (2*(5+size U)) (d,d) ∧
      ExactLeft (2*(5+size U)) false (pairPlay u b a d d) := by
  obtain ⟨o,x,g⟩ := h.second
  have high : Force (2*(5+size U)) false (pairPlay u b a d d) := by
    rw [plain_equiv,pairPlay,view_play x,view_play o]
    apply post h.op (book.stage.second h.op sa one)
    · exact .inl ⟨rfl,h.sub⟩
    · exact arrived
    rw [h.op.ordinary6]
    omega
  exact ⟨⟨x,high⟩,high,fun n hn early => h.block low no (early.weaken (by omega))⟩

theorem Once.refute (h : Once u b d a U) (hv : UT3.Kernel.Budget u n v)
    (time : n<32) (quiet : Mid 4 b U v) : False := by
  obtain ⟨l,hl,need⟩ := hv
  apply quiet l hl
  intro i hi
  obtain ⟨lo,up⟩ := need i hi
  by_cases ib : i=b
  · exact .inl ⟨ib,Nat.le_trans (h.two i (.inl ib)) lo⟩
  have i4 : i≠4 := by intro eq;subst i;have := h.ban;omega
  exact .inr ⟨⟨i4,ib⟩,Nat.le_trans (h.basic i) lo,fun g => Nat.le_trans (h.two i (.inr g)) lo⟩

theorem Once.chooseD (h : Once u b d d U) (move : Move)
    (best : Best (u.play false (b,d)) (2*(5+size U)) move) :
    move=(d,d) := by
  obtain ⟨o,x,_⟩ := h.second
  rcases move with ⟨i,j⟩
  obtain ⟨allow,slot⟩ := (move_iff _ _ _).mp best.1
  rw [next_active,aim_open ((move_iff _ _ _).mp x).2,allows_some] at allow
  subst i
  by_cases dj : d=j
  · rw [dj]
  have od : others 4 b d := ⟨Ne.symm h.op.1.2.1,Ne.symm h.op.1.2.2⟩
  have nd : ¬U d := fun t => (h.sub _ t).2 rfl
  rw [h.layout] at slot
  have oj : others 4 b j := by
    have db := od.2
    unfold wheel at slot
    grind
  have reply := chosen (n:=5+size U) best.1 best.2
  rw [h.layout] at reply
  obtain ⟨v,hv,cap⟩ := across (fun i hi => (h.sub i hi).1) h.op.1.1 od oj dj
    (Nat.le_refl _) _ reply
  have := size_bound U
  exact (h.refute (budget_back o hv) (by omega) cap).elim

theorem Once.secondD (h : Once u b d d U)
    (book : Setup u b d U S) (sa : S d) (one : size S=1)
    (low : 4 ≤ size U) (no : ¬ReadyLine b d U) :
    let w := u.play false (b,d)
    ExactLeft (2*(5+size U)+1) true w ∧
      (∀ m, Best w (2*(5+size U)) m ↔ m=(d,d)) ∧
      ExactLeft (2*(5+size U)) false (pairPlay u b d d d) := by
  have step : Force (2*(6+size U)) false u := by
    rw [plain_equiv]
    exact pre h.op book.stage book.act (by omega)
  have high : Force (2*(5+size U)+1) true (u.play false (b,d)) :=
    pass (step.weaken (by omega)) (no_x_win h.basic) h.second.1
  have safe : ¬(u.play false (b,d)).won true = true := no_x_win (fun i =>
    Nat.le_trans (h.basic i) (by simpa using cost_step h.second.1 false i))
  have val := (h.endgame book sa one low no).2
  exact ⟨prior high safe h.chooseD val, single high safe h.chooseD, val⟩

#print axioms Once.secondD

end Late
end
end UT3.Kernel
