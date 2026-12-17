import Triples.Launch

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

def Universal (a : Sq) := ∀ b, a≠b → ∃ d, through a b d

def Defenders (V : Type) [Table V] (h : Nat) :=
  ∀ a : V, Universal a → ∃ b, a≠b ∧ HitLine (others a b) ∧ Rooted a b h

def deadline (V : Type) [Table V] (h : Nat) :=
  4 * (Table.points (V:=V)).length - 3 + 2*h

def Exact (V : Type) [Table V] (t : Nat) :=
  Force t true (empty : Position V) ∧ ∀ k, k<t → ¬ Force k true (empty : Position V)

def first (t : Nat) (m : Sq × Sq) := Force (t-1) false (empty.play true m)

variable {a b p : Sq} {h : Nat}

theorem universal_of_attack (s : AttackPoint a h) : Universal a := by
  intro b ab
  obtain ⟨d,ok⟩ := s b ab
  exact ⟨d,ok.1⟩

theorem outside_line (full : Universal p) (ab : a≠b) (apart : Apart a b) :
    HitLine (others a b) := by
  have pa : p≠a := by
    intro eq
    subst p
    obtain ⟨d,_,_,_,l,hl,ha,hb,_⟩ := full b ab
    exact apart _ hl ⟨ha,hb⟩
  have pb : p≠b := by
    intro eq
    subst p
    obtain ⟨d,_,_,_,l,hl,hb,ha,_⟩ := full a (Ne.symm ab)
    exact apart _ hl ⟨ha,hb⟩
  let bad := fun i => pair a b i ∨ (through p a i ∨ through p b i)
  have small : size bad ≤ 4 := by
    have z := union_bound (pair a b) (fun i => through p a i ∨ through p b i)
    have y := union_bound (through p a) (through p b)
    have := num_pair ab
    have := one_third p a
    have := one_third p b
    unfold bad
    omega
  have many : size (fun i => i≠p) = Dim+2 := by
    have x := drop_eq (S:=fun _ : Sq => True) (p:=p) trivial
    rw [size_all] at x
    simp at x
    omega
  obtain ⟨q,qp,ok⟩ := choose_outside (S:= fun i => i≠p) (T:=bad) (by omega)
  obtain ⟨d,_,dp,dq,l,hl,lp,lq,ld⟩ := full q (Ne.symm qp)
  have qa : q≠a := fun eq => ok (.inl (.inl eq))
  have qb : q≠b := fun eq => ok (.inl (.inr eq))
  have outA : ¬touches l a := fun la =>
    ok (.inr (.inl ⟨pa,qp,qa,l,hl,lp,la,lq⟩))
  have outB : ¬touches l b := fun lb =>
    ok (.inr (.inr ⟨pb,qp,qb,l,hl,lp,lb,lq⟩))
  exact ⟨l,hl,fun i hi => ⟨fun eq => outA (eq ▸ hi),fun eq => outB (eq ▸ hi)⟩⟩

theorem not_universal (remote : ¬ Universal a) : ∃ b, a≠b ∧ Apart a b := by
  obtain ⟨b,ab,none⟩ : ∃ b, a≠b ∧ ¬∃ d, through a b d := by
    apply Classical.byContradiction
    intro no
    exact remote fun b ne => Classical.byContradiction fun z => no ⟨b,ne,z⟩
  have apart : Apart a b := by
    rintro l hl ⟨la,lb⟩
    have diff := Table.three l hl
    have pick : ∃ d, touches l d ∧ d≠a ∧ d≠b := by
      apply Classical.byContradiction
      intro miss
      have e (d : Sq) (hit : touches l d) : d=a ∨ d=b := by
        by_cases da : d=a
        · exact .inl da
        exact .inr (Classical.byContradiction fun db => miss ⟨d,hit,da,db⟩)
      exact noLine.pair a b l hl e
    obtain ⟨d,ld,da,db⟩ := pick
    exact none ⟨d,ab,da,db,l,hl,la,lb,ld⟩
  exact ⟨b,ab,apart⟩

theorem avoid (full : Universal p) (remote : ¬Universal a) :
    ∃ b, a≠b ∧ Apart a b ∧ HitLine (others a b) := by
  obtain ⟨b,ab,apart⟩ := not_universal remote
  exact ⟨b,ab,apart,outside_line full ab apart⟩

theorem time_eq (h : Nat) : deadline Sq h = 4*Dim+9+2*h := by
  unfold deadline
  rw [Table.order]
  omega

theorem empty_safe (x : Bool) : ¬ (empty : Board).Won x := by
  rintro ⟨l,_,hit⟩
  exact hit l.1 (.inl rfl)

theorem attains (att : AttackPoint a h) (limit : h ≤ Dim) :
    first (deadline Sq h) (a,a) := by
  unfold first
  rw [time_eq, show 4*Dim+9+2*h-1 = 2*(2*Dim+4+h) by omega]
  exact Attack.begin_at att limit

theorem upper (att : AttackPoint a h) (limit : h ≤ Dim) :
    Force (deadline Sq h) true (empty : Board) := by
  rw [time_eq, show 4*Dim+9+2*h=2*(2*Dim+4+h)+1 by omega]
  exact take_step (empty_safe _) (opening_legal a a) (Attack.begin_at att limit)

theorem exceptional (full : Universal p) (a b : Sq) (other : ¬(a=b ∧ Universal a)) :
    ¬ Force (2*(3*Dim+4)+1) false (empty.play true (a,b)) := by
  by_cases ab : a=b
  · subst b
    obtain ⟨c,ac,ap,ln⟩ := avoid full (fun z => other ⟨rfl,z⟩)
    rw [show 3*Dim+4=2*Dim+3+(Dim+1) by omega]
    exact delay ac ⟨Nat.le_refl _,.inr ap⟩ ln
  exact non_double ab

theorem lower (full : Universal p) (defence : Defenders Sq h) (limit : h ≤ Dim) :
    ∀ k, k<deadline Sq h → ¬Force k true (empty : Board) := by
  intro k early fast
  rw [time_eq] at early
  have ready : Force (2*(2*Dim+3+h)+1+1) true (empty : Board) := fast.more (by omega)
  obtain ⟨i,j,_,_,next⟩ := force_take ready (empty_safe true)
  by_cases ok : i=j ∧ Universal i
  · obtain ⟨rfl,hx⟩ := ok
    obtain ⟨b,ab,ln,root⟩ := defence _ hx
    exact delay ab ⟨by omega,.inl ⟨limit,root⟩⟩ ln next
  exact exceptional full _ _ ok (next.more (by omega))

theorem only_doubles (full : Universal p) (limit : h ≤ Dim)
    (m : Sq × Sq) (ok : first (deadline Sq h) m) :
    m.1=m.2 ∧ Universal m.1 := by
  apply Classical.byContradiction
  intro bad
  unfold first at ok
  rw [time_eq] at ok
  exact exceptional full _ _ bad (ok.more (by omega))

/-- The independence criterion for a partial Steiner triple system of
arbitrary order at least seven. All quantities refer to single plies. -/
theorem criterion (att : AttackPoint a h) (defence : Defenders Sq h)
    (limit : h ≤ (Table.points (V:=Sq)).length - 3) :
    Exact Sq (deadline Sq h) ∧ first (deadline Sq h) (a,a) ∧
    (∀ m : Sq × Sq, first (deadline Sq h) m → m.1=m.2 ∧ Universal m.1) := by
  rw [Table.order] at limit
  have hi : h ≤ Dim := by omega
  have full := universal_of_attack att
  exact ⟨⟨upper att hi,lower full defence hi⟩,attains att hi,
    only_doubles full hi⟩

#print axioms criterion

end
end Triples
