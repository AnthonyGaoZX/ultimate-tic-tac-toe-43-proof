import UT3.Kernel.Opening
import UT3.Kernel.Bridge

/-! The first O moves on the actual board. No symmetry assumptions. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical


variable {u : Board} {n : Nat} {a b j k : Sq} {P : Sites}

theorem no_x_win (costs : ∀ i, 1 ≤ charge u i) : ¬u.won true = true := by
  intro h
  obtain ⟨l,_,zero⟩ := won_cost h
  have := costs l.1
  unfold triple at zero
  omega

theorem no_force_first (h : Force (2*n+1) false u) (safe : ¬u.won true = true) :
    Replies n (grid u) u.active (Budget u n) := by
  constructor
  · intro en
    subst n
    obtain ⟨l,hl,z⟩ := h.afford
    refine ⟨l,hl,?_⟩
    simp [quota,triple] at z
    intro i hi
    rcases hi with rfl|rfl|rfl <;> unfold nilV <;> omega
  · intro i j ha hg
    have leg := (move_iff _ _ _).mpr ⟨ha,hg⟩
    have f := force_send h safe ha hg
    rw [← grid_play leg false, ← next_active]
    exact (extract f).mono fun _ yes => budget_back leg yes

theorem conflict (s : Defend n (grid u) u.active (safePair a b True))
    (costs : ∀ i, 1 ≤ charge u i)
    (outside : ∀ i, others a b i → 2 ≤ charge u i) :
    ¬ Force (2*n+1) false u := by
  intro win
  obtain ⟨v,⟨l,hl,w⟩,ok⟩ := s _ (no_force_first win (no_x_win costs))
  apply ok l hl
  intro i hi
  by_cases ia : i=a
  · exact .inl ⟨ia,trivial⟩
  by_cases ib : i=b
  · exact .inr (.inl ib)
  exact .inr (.inr ⟨⟨ia,ib⟩,Nat.le_trans (outside _ ⟨ia,ib⟩) (w _ hi).1⟩)

def blankNet (a : Sq) (P : Sites) : Grid :=
  fun i j => ¬(i=a ∧ (j=a ∨ P j)) ∧ ¬(P i ∧ j=a)

def Spaced (u : Board) (a : Sq) (P : Sites) :=
  ∀ i, 2 ≤ charge u i ∧ (i≠a → ¬P i → 3 ≤ charge u i)

structure Frame (u : Board) (a : Sq) (P : Sites) : Prop where
  layout : grid u = blankNet a P
  active : u.active = aim (grid u) a
  gap : Spaced u a P
  marks : ∀ i, P i → digit (u.atF a) i = 2

structure Sent (u : Board) (a : Sq) (P : Sites) (j : Sq) : Prop where
  layout : grid u = track a P j
  active : u.active = some j
  gap : Spaced u a P
  marks : ∀ i, expand P j i → digit (u.atF a) i = 2

theorem own_if_line (leg : (a,j) ∈ u.moves) (costs : 2 ≤ charge u a)
    (win : aligns (fun i => digit ((u.play false (a,j)).atF a) i == 2) = true) :
    charge (u.play false (a,j)) a = 32 := by
  have placed : (u.play false (a,j)).atF a = put (u.atF a) false j := by
    simp [Board.atF,Board.play]
  rw [placed] at win
  have upd := put_spec _ false _ (legal_parts leg).2
  have low : owner (u.atF a) ≠ 1 := by
    intro bad
    have := owner_zero bad
    unfold charge at costs
    omega
  have own : owner (put (u.atF a) false j) = 2 := by
    have limit := (u.atF a).isLt
    have order : owner (u.atF a) < 3 := by
      unfold owner
      omega
    have eq := upd.2
    simp [updatedOwner,color] at eq
    have form : aligns (fun i => updateDigit (u.atF a) false j i == 2) = true := by
      simpa only [upd.1] using win
    simp [form] at eq
    split at eq <;> omega
  unfold charge
  rw [placed,show cost (put (u.atF a) false j) = smallCost (put (u.atF a) false j)
    from infoCost.property _]
  simp [smallCost,own]

theorem Frame.send (s : Frame u a P) (h : Force (2*n+1) false u)
    (ja : j≠a) (nj : ¬P j) :
    ∃ w, Sent w a P j ∧ Force (2*n) true w ∧
      ((∃ l ∈ lines, ∀ i, touches l i → expand P j i) → charge w a = 32) := by
  have open1 : grid u a j := by rw [s.layout]; simp [blankNet,ja,nj]
  have allow : allows u.active a := .inr (s.active.trans (aim_open open1))
  have safe := no_x_win (u:=u) fun i => Nat.le_trans (by decide : 1 ≤ 2) (s.gap i).1
  have leg := (move_iff _ _ _).mpr ⟨allow,open1⟩
  let w := u.play false (a,j)
  have layout : grid w = track a P j := by
    rw [show w = _ from rfl,grid_play leg false,s.layout]
    apply grid_eq
    unfold erase blankNet track
    grind
  have marks (i) (hi : expand P j i) : digit (w.atF a) i = 2 := by
    unfold w
    rw [cells_after leg]
    rcases hi with old|same
    · simp [s.marks i old,color]
    · simp [same,color]
  refine ⟨w,⟨layout,?_,?_,marks⟩,force_send h safe allow open1,?_⟩
  · have empty : grid w j j := by rw [layout]; simp [track,ja]
    exact (next_active u false a j).trans (aim_open empty)
  · intro i
    have low := cost_step leg false i
    simp at low
    obtain ⟨x,y⟩ := s.gap i
    exact ⟨Nat.le_trans x low,fun p q => Nat.le_trans (y p q) low⟩
  · rintro ⟨l,hl,whole⟩
    apply own_if_line leg (s.gap a).1
    apply List.any_eq_true.mpr
    have m1 := marks l.1 (whole _ (Or.inl rfl))
    have m2 := marks l.2.1 (whole _ (Or.inr (.inl rfl)))
    have m3 := marks l.2.2 (whole _ (Or.inr (.inr rfl)))
    refine ⟨l,hl,?_⟩
    change ((digit (w.atF a) l.1 == 2) && (digit (w.atF a) l.2.1 == 2) &&
      (digit (w.atF a) l.2.2 == 2)) = true
    simp [m1,m2,m3]

theorem Sent.back (s : Sent u a P j) (ja : j≠a) (pj : ¬P j)
    (leg : (j,a) ∈ u.moves) : Frame (u.play true (j,a)) a (expand P j) := by
  let w := u.play true (j,a)
  change Frame w a (expand P j)
  refine ⟨?_,next_active u true j a,?_,?_⟩
  · unfold w
    rw [grid_play leg,s.layout]
    apply grid_eq
    unfold erase track blankNet expand
    grind
  · intro i
    have low := cost_step leg true i
    simp only [and_true] at low
    obtain ⟨x,y⟩ := s.gap i
    by_cases e : i=j
    · subst i
      have z := y ja pj
      simp at low
      unfold w expand
      exact ⟨by omega,by simp⟩
    simp [e] at low
    exact ⟨Nat.le_trans x low,fun p q => Nat.le_trans (y p (fun pi => q (.inl pi))) low⟩
  · intro i hi
    unfold w
    rw [cells_after leg]
    simp [Ne.symm ja,s.marks i hi]

/-- The deadline pays for 22 X moves here. It covers deviations short
of the last exit once field a is blocked, and the first two departures. -/
theorem Sent.exclude (s : Sent u a P j) (pa : ¬P a) (ja : j≠a) (pj : ¬P j)
    (good : size P ≤ 1 ∨ n < charge u a) (time : n+size P≤20)
    (reg : j=k → size P<7) (ka : k≠a) (leg : (j,k) ∈ u.moves)
    (hx : Force (2*n+1) false (u.play true (j,k))) : False := by
  have ok : Defend n (grid (u.play true (j,k))) (u.play true (j,k)).active
      (safePair a k (size P≤1)) := by
    rw [next_active,grid_play leg,s.layout]
    exact deviation (Ne.symm ka) pa pj ja reg (fun h => h) time
  have cost (i : Sq) : 1 ≤ charge (u.play true (j,k)) i ∧
      (i≠a → 2 ≤ charge (u.play true (j,k)) i) := by
    have low := cost_step leg true i
    simp at low
    by_cases e : i=j
    · subst i
      have := (s.gap j).2 ja pj
      simp at low
      omega
    have := (s.gap i).1
    simp [e] at low
    omega
  obtain ⟨v,⟨l,hl,w⟩,safe⟩ := ok _ (no_force_first hx (no_x_win (fun i => (cost i).1)))
  apply safe l hl
  intro i hi
  obtain ⟨lo,hi'⟩ := w i hi
  by_cases ia : i=a
  · subst i
    have pay := cost_step leg true a
    simp [Ne.symm ja] at pay
    exact .inl ⟨rfl,by omega⟩
  by_cases ik : i=k
  · exact .inr (.inl ik)
  exact .inr (.inr ⟨⟨ia,ik⟩,Nat.le_trans ((cost _).2 ia) lo⟩)

theorem Sent.returnOnly (s : Sent u a P j) (h : Force (2*(n+1)) true u)
    (pa : ¬P a) (ja : j≠a) (pj : ¬P j) (lt : size P<7)
    (good : size P ≤ 1 ∨ n < charge u a) (time : n+size P≤20) :
    ∃ w, Frame w a (expand P j) ∧ Force (2*n+1) false w := by
  rw [Nat.mul_succ] at h
  have safe := no_x_win (u:=u) fun i => Nat.le_trans (by decide : 1 ≤ 2) (s.gap i).1
  obtain ⟨i,k,hi,hg,hx⟩ := force_take h safe
  have leg := (move_iff _ _ _).mpr ⟨hi,hg⟩
  rw [s.active,allows_some] at hi
  subst i
  by_cases ka : k=a
  · subst k
    exact ⟨_,s.back ja pj leg,hx⟩
  exact (s.exclude pa ja pj good time (fun _ => lt) ka leg hx).elim

theorem Sent.must (s : Sent u a P j) (h : Force (2*(n+1)) true u)
    (pa : ¬P a) (ja : j≠a) (pj : ¬P j)
    (tiny : size P ≤ 1) (time : n+size P≤20) :
    ∃ w, Frame w a (expand P j) ∧ Force (2*n+1) false w :=
  s.returnOnly h pa ja pj (by omega) (.inl tiny) time

theorem Sent.blocked (s : Sent u a P j) (h : Force (2*18) true u)
    (ab : a≠b) (centre : a=4 ∨ b=4) (res : Reserved a b j P)
    (sizeP : size P = 2) (taken : charge u a = 32) : False := by
  have race := extract h
  rw [s.layout,s.active] at race
  obtain ⟨v,⟨l,hl,required⟩,safe⟩ :=
    after_three (n:=18) ab centre res (by omega) _ race
  apply safe l hl
  intro i hi
  obtain ⟨enough,le⟩ := required _ hi
  have ne : i≠a := by intro eq; subst i; omega
  obtain ⟨base,extra⟩ := s.gap i
  exact ⟨ne, Nat.le_trans base enough,fun np => Nat.le_trans (extra ne np) enough⟩

def vacantSet : Sites := fun _ => False

theorem triple_route {x y z : Sq} (ab : a≠b) (centre : a=4 ∨ b=4)
    (diff : different x y z) (hx : others a b x) (hy : others a b y) (hz : others a b z)
    (row : (x,y,z) ∈ lines) (fr : Frame u a vacantSet) (h : Force 41 false u) : False := by
  have xy := diff.1
  have xz := diff.2.1
  have yz := diff.2.2
  let F := expand vacantSet x
  let T := expand F y
  have first : ¬vacantSet x := by simp [vacantSet]
  have second : ¬F y := by simp [F,expand,vacantSet,Ne.symm xy]
  have count0 : size vacantSet = 0 := size_none
  have count1 : size F = 1 := (insert_eq (S:=vacantSet) (p:=x) first).trans
    (by rw [count0])
  have count2 : size T = 2 := (insert_eq (S:=F) (p:=y) second).trans (by rw [count1])
  have third : Reserved a b z T := by
    refine ⟨?_,hz.1,?_,fun he => (hz.2 he).elim⟩
    · intro i hi
      unfold T F expand vacantSet at hi
      grind
    · simp [T,F,expand,vacantSet,Ne.symm xz,Ne.symm yz]
  have line : ∃ l ∈ lines, ∀ i, touches l i → expand T z i := by
    refine ⟨(x,y,z),row,?_⟩
    simp [touches,T,F,expand]
  obtain ⟨w1,s1,h1,_⟩ := fr.send (n:=20) h hx.1 first
  obtain ⟨w2,s2,h2⟩ := s1.must (n:=19) h1 (by simp [vacantSet]) hx.1 first
    (by omega) (by omega)
  obtain ⟨w3,s3,h3,_⟩ := s2.send (n:=19) h2 hy.1 second
  have nf : ¬F a := by simp [F,expand,vacantSet,Ne.symm hx.1]
  obtain ⟨w4,s4,h4⟩ := s3.must (n:=18) h3 nf hy.1 second
    (by change size F ≤ 1; omega) (by change 18 + size F ≤ 20; omega)
  obtain ⟨w5,s5,h5,claim⟩ := s4.send (n:=18) h4 hz.1 third.2.2.1
  exact s5.blocked h5 ab centre third count2 (claim line)

theorem double_start (fr : Frame u a vacantSet) : ¬ Force 41 false u := by
  have choose : ∀ a : Sq, ∃ b : Sq, a≠b ∧ (a=4 ∨ b=4) ∧
      ((others a b 0 ∧ others a b 1 ∧ others a b 2) ∨
       (others a b 6 ∧ others a b 7 ∧ others a b 8)) := by
    unfold others
    decide
  obtain ⟨b,ab,centre,first|last⟩ := choose a
  · exact triple_route ab centre (by simp [different]) first.1 first.2.1 first.2.2
      (by simp [lines]) fr
  · exact triple_route ab centre (by simp [different]) last.1 last.2.1 last.2.2
      (by simp [lines]) fr

theorem empty_grid : grid empty = freeGrid := by
  have zero : ∀ i j : Sq, digit (empty.atF i) j = 0 := by decide
  apply grid_eq
  intro i j
  simp [grid_iff,zero,freeGrid]

theorem empty_charge (i : Sq) : charge empty i = 3 := by
  unfold charge
  rw [show cost (empty.atF i) = smallCost (empty.atF i) from infoCost.property _]
  have z : ∀ k : Sq, smallCost (empty.atF k) = 3 := by decide +kernel
  exact z i

/-- There is no strategy forcing a win in the first 42 plies, including
the opponent's last turn. The entire derivation is kernel checked. -/
theorem lower : ¬ Force 42 true empty := by
  intro h
  have clear := no_x_win (u:=empty) fun i => by rw [empty_charge]; decide
  obtain ⟨i,j,hi,hg,hx⟩ := force_take (n:=41) h clear
  have leg := (move_iff _ _ _).mpr ⟨hi,hg⟩
  let w := empty.play true (i,j)
  have setup : Spaced w i vacantSet := by
    intro k
    have step := cost_step leg true k
    rw [empty_charge] at step
    simp at step
    change 2 ≤ charge (empty.play true (i,j)) k ∧
      (k ≠ i → ¬ vacantSet k → 3 ≤ charge (empty.play true (i,j)) k)
    by_cases e : k=i <;> simp [e] at step ⊢ <;> omega
  have layout : grid w = erase freeGrid i j := by
    unfold w
    rw [grid_play leg,empty_grid]
  have active := next_active empty true i j
  by_cases eq : i=j
  · subst j
    have fr : Frame (empty.play true (i,i)) i vacantSet := by
      refine ⟨?_,active,setup,by simp [vacantSet]⟩
      rw [layout]
      apply grid_eq
      simp [blankNet,erase,freeGrid,vacantSet]
    exact double_start fr hx
  · apply conflict (n:=20) (a:=i) (b:=j) _ _ _ hx
    · rw [active,layout]
      exact offdiag eq (by decide)
    · exact fun k => Nat.le_trans (by decide : 1≤2) (setup k).1
    · exact fun k _ => (setup k).1

#print axioms lower
end
end UT3.Kernel
