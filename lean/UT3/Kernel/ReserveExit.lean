import UT3.Kernel.Joint

/-! Keep the exit b4 in reserve. All the other exits from b are equally good for O. Every one forces X to return to b. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Late
open Prefix Shift

variable {a b c d f i j k p q r : Sq} {m n : Nat} {T I W P M U S D : Sites} {v : Profile}
    {e w : Grid} {g : Option Sq} {B : Goal} {u : Board} {path : List Sq}

theorem chosen (leg : (i,j) ∈ u.moves)
    (win : Force (2*n) false (u.play true (i,j))) :
    Replies n (erase (grid u) i j) (aim (erase (grid u) i j) j)
      (shift (Budget u (n+1)) i) := by
  rw [← grid_play leg true,← next_active]
  by_cases won : (u.play true (i,j)).won true = true
  · have done : shift (Budget u (n+1)) i nilV := budget_pull leg (won_budget won n)
    constructor
    · exact fun _ => done
    intro q r _ _
    cases n <;> rw [Race]
    · exact done
    exact Or.inl done
  have o := no_force_first (n:=n) (win.weaken (by omega)) won
  refine ⟨fun eq => budget_pull leg (o.1 eq),?_⟩
  intro q r allow space
  exact (o.2 q r allow space).mono fun _ h => budget_pull leg h

structure Reserve (u : Board) (b : Sq) (U : Sites) : Prop where
  ne : (4 : Sq) ≠ b
  sub : ∀ i, U i → others 4 b i
  slots : grid u = circle 4 b U
  act : u.active = aim (grid u) b
  basic : ∀ i, 1 ≤ charge u i
  two : ∀ i, i=b ∨ U i → 2 ≤ charge u i
  ban : 32 ≤ charge u 4
  high : Force (2*(6+size U)) false u

theorem initial (nd : path.Nodup) (nc : 4∉path) (len : path.length=7)
    (b4 : b≠4) (fresh : b∉path) :
    Reserve (at17 path b) b (others 4 b) := by
  obtain ⟨fr,num⟩ := path_standard nd nc
  obtain ⟨s,lock⟩ := open7 fr b4 fresh (by omega)
  have x := (playO fr b4 (show ¬used path b from fresh)).2.2.2 b
  have step (i) := cost_step x true i
  have gap (i : Sq) : 2 ≤ charge (at17 path b) i := by
    have w := step i
    unfold at17 pairPlay
    by_cases eq : i=b
    · subst i
      have := (s.gap b).2 b4 (by simp [others])
      simp at w
      omega
    have := (s.gap i).1
    simp [eq] at w
    omega
  refine ⟨Ne.symm b4,fun _ h => h,?_,next_active _ _ _ _,
    fun i => Nat.le_trans (by decide : 1≤2) (gap i),fun i _ => gap i,?_,?_⟩
  · rw [at17,pairPlay,grid_play x,s.layout]
    apply grid_eq
    unfold track erase circle wheel edge others
    grind
  · have w := step 4
    simp [Ne.symm b4] at w
    unfold at17 pairPlay
    omega
  · rw [num_others (Ne.symm b4)]
    have w := upperMove (n:=13) fr b4 fresh (by omega) (by omega)
    rw [ite_eq_left (show size (used path)=7 by omega)] at w
    exact w

theorem Reserve.refute (h : Reserve u b U) (hv : Budget u n v)
    (time : n<32) (quiet : Mid 4 b U v) : False := by
  obtain ⟨l,hl,need⟩ := hv
  apply quiet l hl
  intro i hi
  obtain ⟨lo,up⟩ := need i hi
  by_cases ib : i=b
  · exact .inl ⟨ib,Nat.le_trans (h.two i (.inl ib)) lo⟩
  have i4 : i≠4 := by
    intro eq
    subst i
    have := h.ban
    omega
  exact .inr ⟨⟨i4,ib⟩,Nat.le_trans (h.basic i) lo,fun g => Nat.le_trans (h.two i (.inr g)) lo⟩

theorem Reserve.time (h : Reserve u b U) : ExactLeft (2*(6+size U)) false u := by
  refine ⟨h.high,?_⟩
  intro n hn early
  have o := no_force_first (n:=5+size U) (early.weaken (by omega)) (no_x_win h.basic)
  rw [h.act,h.slots] at o
  obtain ⟨v,hv,cap⟩ := round h.ne (.inl rfl) h.sub (n:=5+size U) rfl _ o
  have := size_mono h.sub
  rw [num_others h.ne] at this
  exact h.refute hv (by omega) cap

def Best (u : Board) (n : Nat) (m : Move) : Prop :=
  m ∈ u.moves ∧ Force n false (u.play true m)

theorem single {move : Move} (high : Force (n+1) true u)
    (safe : ¬u.won true = true) (only : ∀ m, Best u n m → m=move) :
    ∀ m, Best u n m ↔ m=move := by
  obtain ⟨i,j,allow,slot,w⟩ := force_take high safe
  have good : Best u n (i,j) := ⟨(move_iff _ _ _).mpr ⟨allow,slot⟩,w⟩
  intro m
  exact ⟨only m,fun eq => (eq.trans (only _ good).symm).symm ▸ good⟩

theorem prior {move : Move} (high : Force (n+1) true u) (safe : ¬u.won true = true)
    (only : ∀ m, Best u n m → m=move)
    (low : ExactLeft n false (u.play true move)) :
    ExactLeft (n+1) true u := by
  refine ⟨high,?_⟩
  intro j hj w
  have step : Force n true u := w.weaken (by omega)
  cases n with
  | zero => exact safe step
  | succ n =>
    obtain ⟨i,k,a,g,next⟩ := force_take step safe
    have eq := only (i,k) ⟨(move_iff _ _ _).mpr ⟨a,g⟩,next.weaken (by omega)⟩
    rw [eq] at next
    exact low.2 _ (by omega) next

theorem Reserve.out (h : Reserve u b U) (uk : U k) :
    (b,k) ∈ u.moves ∧ (u.play false (b,k)).active = some k ∧
    ¬(u.play false (b,k)).won true = true ∧
    Force (2*(5+size U)+1) true (u.play false (b,k)) := by
  have kb := (h.sub k uk).2
  have bk : grid u b k := by rw [h.slots];exact .inl (.inr (.inl ⟨rfl,uk⟩))
  have act : allows u.active b := .inr (h.act.trans (aim_open bk))
  have leg := (move_iff _ _ _).mpr ⟨act,bk⟩
  have openK : grid (u.play false (b,k)) k b := by
    rw [grid_play leg,h.slots]
    exact ⟨.inl (.inr (.inr ⟨rfl,uk⟩)),by grind⟩
  refine ⟨leg,(next_active _ _ _ _).trans (aim_open openK),no_x_win ?_,?_⟩
  · intro i
    apply Nat.le_trans (h.basic i)
    simpa using cost_step leg false i
  exact force_send (h.high.weaken (by omega)) (no_x_win h.basic) act bk

theorem Reserve.reply (h : Reserve u b U) (uk : U k) :
    ∀ move, Best (u.play false (b,k)) (2*(5+size U)) move ↔ move=(k,b) := by
  obtain ⟨leg,act,safe,high⟩ := h.out uk
  apply single high safe
  rintro ⟨i,c⟩ ⟨x,win⟩
  obtain ⟨allow,slot⟩ := (move_iff _ _ _).mp x
  rw [act,allows_some] at allow
  subst i
  by_cases eq : b=c
  · rw [eq]
  have ka := (h.sub _ uk).1
  have kb := (h.sub _ uk).2
  have a4 : ¬U 4 := fun t => (h.sub _ t).1 rfl
  have ac : (4 : Sq)≠c := by
    rw [grid_play leg,h.slots] at slot
    unfold erase circle edge wheel others at slot
    grind
  have o := chosen (n:=5+size U) x win
  rw [grid_play leg,h.slots] at o
  obtain ⟨v,hv,cap⟩ := before_release ⟨h.ne,ac,eq⟩ h.sub uk (Nat.le_refl _) o
  have := size_mono h.sub
  rw [num_others h.ne] at this
  exact (h.refute (budget_back leg hv) (by omega) cap).elim

theorem Reserve.again (h : Reserve u b U) (uk : U k) :
    Reserve (pairPlay u b k k b) b (without U k) := by
  have leg := (h.out uk).1
  obtain ⟨x,win⟩ := (h.reply uk _).mpr rfl
  have cost (i : Sq) :
      charge u i ≤ charge (pairPlay u b k k b) i + (if i=k then 1 else 0) := by
    have one := cost_step leg false i
    have two := cost_step x true i
    simp at one two
    unfold pairPlay
    omega
  have kb := (h.sub _ uk).2
  have k4 := (h.sub _ uk).1
  refine ⟨h.ne,fun i hi => h.sub i hi.1,?_,next_active _ _ _ _,?_,?_,?_,?_⟩
  · rw [pairPlay,grid_play x,grid_play leg,h.slots]
    exact erase_loop h.ne h.sub uk
  · intro i
    have z := cost i
    by_cases ik : i=k
    · subst i;have := h.two k (.inr uk);simp at z;omega
    have := h.basic i
    rw [ite_eq_right ik] at z
    omega
  · intro i hi
    have ik : i≠k := by unfold without at hi;grind
    have z := cost i
    rw [ite_eq_right ik,Nat.add_zero] at z
    exact Nat.le_trans (h.two _ (by unfold without at hi;grind)) z
  · have z := cost 4
    rw [ite_eq_right (Ne.symm k4),Nat.add_zero] at z
    exact Nat.le_trans h.ban z
  have eq := drop_eq uk
  unfold without
  rw [show 6 + size (fun i => U i ∧ i≠k) = 5 + size U by omega]
  exact win

theorem Reserve.accurate (h : Reserve u b U) (uk : U k) :
    ExactLeft (2*(5+size U)+1) true (u.play false (b,k)) := by
  obtain ⟨_,_,safe,high⟩ := h.out uk
  apply prior (move:=(k,b)) high safe (fun m => (h.reply uk m).mp)
  have eq : 6+size (without U k) = 5+size U := by
    have := drop_eq uk
    unfold without;omega
  have lower := (h.again uk).time
  rwa [eq] at lower

def continueAt (b : Sq) (u : Board) : List Sq → Board
  | [] => u
  | i::is => pairPlay (continueAt b u is) b i i b

def left (b : Sq) (ys : List Sq) : Sites :=
  fun i => others 4 b i ∧ i∉ys

theorem progress {ys : List Sq} (h : Reserve u b (others 4 b))
    (ok : ys.Nodup) (ne : 4∉ys) (nb : b∉ys) :
    Reserve (continueAt b u ys) b (left b ys) ∧ size (left b ys)+ys.length=7 := by
  induction ys with
  | nil =>
    rw [continueAt,show left b [] = others 4 b by funext i; simp [left]]
    exact ⟨h,num_others h.ne⟩
  | cons i ys ih =>
    obtain ⟨ni,distinct⟩ := List.nodup_cons.mp ok
    simp only [List.mem_cons,not_or] at ne nb
    obtain ⟨last,count⟩ := ih distinct ne.2 nb.2
    have hi : left b ys i := ⟨⟨Ne.symm ne.1,Ne.symm nb.1⟩,ni⟩
    have eq : left b (i::ys) = without (left b ys) i := by
      funext j
      simp [left,without];grind
    rw [eq,continueAt,List.length_cons]
    refine ⟨last.again hi,?_⟩
    have := drop_eq hi
    unfold without
    omega

def after (path : List Sq) (b : Sq) (ys : List Sq) :=
  continueAt b (at17 path b) ys

/-- Every physical history after the central opening and before b4.
t=17+2|ys|. The next noncentral exit, if any, forces exactly one X move. -/
theorem reserved {ys : List Sq} (nd : path.Nodup) (nc : 4∉path) (len : path.length=7)
    (b4 : b≠4) (fresh : b∉path) (ok : ys.Nodup) (ne : 4∉ys) (nb : b∉ys) :
    let u := after path b ys
    ExactLeft (26-2*ys.length) false u ∧
    (∀ m ∈ u.moves, m.1=b ∧ (m.2=4 ∨ left b ys m.2)) ∧
    (b,4)∈u.moves ∧
    ∀ k, left b ys k →
      (b,k)∈u.moves ∧ ExactLeft (25-2*ys.length) true (u.play false (b,k)) ∧
      (∀ m, Best (u.play false (b,k)) (24-2*ys.length) m ↔ m=(k,b)) ∧
      ExactLeft (24-2*ys.length) false (pairPlay u b k k b) := by
  obtain ⟨h,r⟩ := progress (initial nd nc len b4 fresh) ok ne nb
  let u := after path b ys
  let U := left b ys
  change Reserve u b U at h
  change size U + ys.length=7 at r
  have ba : grid u b 4 := by rw [h.slots]; exact .inr ⟨rfl,rfl⟩
  have act : u.active=some b := h.act.trans (aim_open ba)
  rw [show 26-2*ys.length=2*(6+size U) by omega]
  refine ⟨h.time,?_,(move_iff _ _ _).mpr ⟨.inr act,ba⟩,?_⟩
  · rintro ⟨i,j⟩ leg
    obtain ⟨a,g⟩ := (move_iff u i j).mp leg
    rw [act,allows_some] at a
    rw [h.slots] at g
    change i=b ∧ (j=4 ∨ U j)
    unfold circle edge wheel others at g
    grind
  intro k hk
  change U k at hk
  have d : size (without U k)+1=size U := drop_eq hk
  rw [show 25-2*ys.length=2*(5+size U)+1 by omega,
    show 24-2*ys.length=2*(5+size U) by omega]
  refine ⟨(h.out hk).1,h.accurate hk,h.reply hk,?_⟩
  rw [show 5+size U=6+size (without U k) by omega]
  exact (h.again hk).time

#print axioms reserved

end Late
end
end UT3.Kernel
