import Triples.Special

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

namespace Attack

variable {u : Position Sq} {a b c d f i j k p q : Sq} {R S : SetV Sq} {P Q : Prop}
    {h t : Nat}

/- R consists of the unplayed exits from the first field.
All other fields are empty or contain just the returning mark. -/
structure Launch (u : Board) (a : Sq) (R : Sites) : Prop where
  aim : u.active = Triples.aim (grid u) a
  loop : ¬R a
  center : ∀ i, grid u a i ↔ R i
  X : ∀ i, i≠a → ∀ j, u.mark true i j ↔ ¬R i ∧ j=a
  O : ∀ i, i≠a → ∀ j, ¬u.mark false i j
  safe : ∀ i, i≠a → ¬u.owner false i

theorem start (a : Sq) : Launch (empty.play true (a,a)) a (fun i => i≠a) := by
  refine ⟨next_active _ _ _ _,by simp,?_,?_,?_,?_⟩
  · rw [grid_play',empty_grid]
    simp [erase,freeGrid]
  · intro i ia j
    simp [mark_after,empty,ia]
  · intro i _ j
    simp [mark_after,empty]
  · intro i _
    simp [owner_after,empty]

theorem Launch.outside (w : Launch u a R) (ia : i≠a) (j : Sq) :
    grid u i j ↔ R i ∨ j≠a := by
  simp only [grid,w.X i ia,w.O i ia]
  grind

theorem Launch.safe_after (w : Launch u a R) (b : Sq) :
    ∀ i, i≠a → ¬ (u.play false (a,b)).owner false i := by
  intro i ia
  simp [owner_after,w.safe i ia,ia]

theorem Launch.open (w : Launch u a R) (rb : R b) (j : Sq) :
    (u.play false (a,b)).moves (b,j) := by
  have ne : b≠a := by have := w.loop; grind
  have space : grid (u.play false (a,b)) b j := by
    rw [grid_play']
    exact ⟨(w.outside ne j).mpr (.inl rb),by grind⟩
  exact ⟨.inr ((next_active _ _ _ _).trans (aim_open space)),space⟩

theorem Launch.more (w : Launch u a R) (rb : R b) :
    Launch ((u.play false (a,b)).play true (b,a)) a (without R b) := by
  have ne : b≠a := by have := w.loop; grind
  refine ⟨next_active _ _ _ _,fun q => w.loop q.1,?_,?_,?_,?_⟩
  · intro i
    rw [grid_play',grid_play']
    have := w.center i
    unfold erase without
    grind
  · intro i ia j
    have := w.X i ia j
    rw [mark_after,mark_after]
    unfold without
    grind
  · intro i ia j
    simp [mark_after,w.O i ia j,ia]
  · intro i ia
    have no := w.safe_after b i ia
    rw [owner_after]
    exact fun e => e.elim no (fun t => nomatch t.1)

theorem Launch.go (w : Launch u a R) (rb : R b) (only : ∀ j, R j → j=b)
    (s : Strong a b d h) :
    PositionOK ((u.play false (a,b)).play true (b,b)) a b d b
      (outer a b d) (outer a b d) True True := by
  have ab := s.distinct.1
  have ad := s.distinct.2.1
  have bd := s.distinct.2.2
  have fresh (i : Sq) : R i ↔ i=b := ⟨only _,fun eq => eq.symm ▸ rb⟩
  let v := (u.play false (a,b)).play true (b,b)
  have vac : grid v = erase (erase (grid u) a b) b b := by
    unfold v
    rw [grid_play',grid_play']
  have paid (i) (ia : i≠a) (ib : i≠b) : v.mark true i a :=
    .inl (.inl ((w.X _ ia a).mpr ⟨fun h => ib (only i h),rfl⟩))
  refine ⟨next_active _ _ _ _,.inl ⟨rfl,.inl (.inl trivial)⟩,?_,?_,?_,
    paid _ (Ne.symm ad) (Ne.symm bd),by simp,by simp,fun _ z => z,fun _ z => z,
    fun _ _ hi => hi,?_⟩
  · intro i
    rw [vac]
    have := w.outside (Ne.symm ab) i
    unfold home outer others erase
    grind
  · intro i
    rw [vac]
    have := w.outside (Ne.symm ad) i
    have := fresh d
    unfold far outer others erase
    grind
  · intro i z
    have no := w.safe_after b i z.1
    rw [owner_after]
    exact fun e => e.elim no (fun t => nomatch t.1)
  · intro i hi
    have ia := hi.1.1
    have ib := hi.1.2
    refine ⟨paid i ia ib,?_,?_,fun q => (q ⟨hi,hi⟩).elim,fun q => (q hi).elim⟩
    · rw [vac]
      have := w.outside ia b
      unfold erase
      grind
    · rw [vac]
      have := w.outside ia d
      unfold erase
      grind

theorem Launch.finish (w : Launch u a R) (attack : AttackPoint a h)
    (limit : h≤Dim) (num : size R = t+1) :
    Force (2*((t+1)+(Dim+2+h))) false u := by
  induction t generalizing R u with
  | zero =>
    obtain ⟨p,hp⟩ := pick (S:=R) (by omega)
    have active := w.aim.trans (aim_open ((w.center _).mpr hp))
    rw [Nat.add_comm (0+1),Nat.mul_succ]
    apply all_replies (clear a a (fun i hi => w.safe i hi.1))
      ⟨(a,p),.inr active,(w.center _).mpr hp⟩
    rintro i b ⟨ok,arc⟩
    change allows u.active i at ok
    rw [active,allows_some] at ok
    subst i
    have rb := (w.center b).mp arc
    have ab : a≠b := by have := w.loop; grind
    have last (i : Sq) (hi : R i) : i=b := small_iff.mp (by omega : size R ≤ 1) _ _ hi rb
    obtain ⟨d,s⟩ := attack b ab
    apply take_step (clear a a (fun i z => w.safe_after b i z.1)) (w.open rb b)
    apply (w.go rb last s).complete s limit
    · intro q bad
      rw [grid_play',grid_play'] at bad
      have eq := last q ((w.center _).mp bad.1.1)
      exact bad.1.2 ⟨rfl,eq⟩
    · simp [liveExits,num_outer s.distinct]
      omega
  | succ t ih =>
    obtain ⟨p,hp⟩ := pick (S:=R) (by omega)
    have active := w.aim.trans (aim_open ((w.center _).mpr hp))
    rw [Nat.succ_add,Nat.mul_succ]
    apply all_replies (clear a a (fun i hi => w.safe i hi.1))
      ⟨(a,p),.inr active,(w.center _).mpr hp⟩
    rintro i b ⟨ok,arc⟩
    change allows u.active i at ok
    rw [active,allows_some] at ok
    subst i
    have rb := (w.center b).mp arc
    apply take_step (clear a a (fun i z => w.safe_after b i z.1)) (w.open rb a)
    apply ih (w.more rb)
    have len := drop_eq rb
    unfold without
    omega

theorem begin_at (attack : AttackPoint a h) (limit : h≤Dim) :
    Force (2*(2*Dim+4+h)) false (empty.play true (a,a)) := by
  have card : size (fun i => i≠a) = Dim+2 := by
    have s := drop_eq (S:=fun _ : Sq => True) (p:=a) trivial
    rw [size_all] at s
    simp at s
    omega
  rw [show 2*Dim+4+h=(Dim+1+1)+(Dim+2+h) by omega]
  exact (start a).finish attack limit card

end Attack

end
end Triples
