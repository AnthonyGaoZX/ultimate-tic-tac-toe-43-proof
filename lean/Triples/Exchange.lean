import Triples.Offense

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

def Turn (u : Board) (a b d f j : Sq) (count : Nat) :=
  let v := u.play false (f,j)
  ∃ (i k : Sq) (R S : Sites) (P Q : Prop),
    v.moves (i,k) ∧ PositionOK (v.play true (i,k)) a b d k R S P Q ∧
    liveExits R S P Q + 1 = count

def consume (R : Sites) (x f k : Sq) : Sites :=
  fun i => R i ∧ ¬(f=x ∧ k=i)

theorem cost_cut (R : Sites) (x f k : Sq) (used : f=x → R k) :
    size (consume R x f k) + bit (f=x) = size R := by
  by_cases eq : f=x
  · rw [bit_true eq]
    have del := drop_eq (used eq)
    rw [←del]
    exact congrArg (· + 1) (size_eq (by unfold consume; grind))
  rw [bit_false eq,Nat.add_zero]
  apply size_eq
  unfold consume
  grind

theorem phase_next (ne : b≠d) (now : phase b d f R S P Q)
    (waiting : P ∨ Q → S k) (step : (f=b ∧ R k) ∨ (f=d ∧ S k)) :
    phase b d (if R k ∧ S k then b else d) (consume R b f k) (consume S d f k) P Q := by
  unfold phase at now ⊢
  by_cases ready : R k ∧ S k
  · rw [ite_eq_left ready]
    rcases now with ⟨eq,either|⟨j,rj,sj,rule⟩⟩|⟨eq,_,_,sub⟩
    · exact .inl ⟨rfl,.inl either⟩
    · refine .inl ⟨rfl,.inr ⟨j,?_,?_,?_⟩⟩ <;> unfold consume <;> grind
    · refine .inl ⟨rfl,.inr ⟨k,?_,?_,?_⟩⟩ <;> unfold consume <;> grind
  rw [ite_eq_right ready]
  right
  unfold consume
  grind

theorem keep_outer {r s : Prop} (bound : Outer u a b d i r s)
    (ne : i≠f) (nd : i≠k) (j q : Sq) :
    Outer ((u.play false (f,j)).play true (k,q)) a b d i r s := by
  obtain ⟨a1,slot1,slot2,play,held⟩ := bound
  constructor
  · exact .inl (.inl a1)
  · rw [grid_play',grid_play']
    unfold erase
    grind
  · rw [grid_play',grid_play']
    unfold erase
    grind
  · exact fun h => .inl (.inl (play h))
  · exact fun x y => .inl (.inl (held x y))

theorem PositionOK.ordinary (w : PositionOK u a b d f R S P Q)
    (s : Strong a b d h) (ord : outer a b d k)
    (step : (f=b ∧ R k) ∨ (f=d ∧ S k)) :
    Turn u a b d f k (liveExits R S P Q) := by
  have ne := s.distinct.2.2
  have kb := ord.1.2
  have kd := ord.2
  have kf : k≠f := by grind
  have info := w.outside k ord
  let v := u.play false (f,k)
  let q := if R k ∧ S k then b else d
  let z := v.play true (k,q)
  let R' := consume R b f k
  let S' := consume S d f k
  have free : grid v k q := by
    unfold v
    rw [grid_play']
    refine ⟨?_,by grind⟩
    unfold q
    split
    · exact info.first.mpr (by assumption)
    · exact info.second.mpr (by grind)
  have can : v.moves (k,q) := by
    refine ⟨.inr ?_,free⟩
    exact (next_active _ _ _ _).trans (aim_open free)
  have vacant : grid z = erase (erase (grid u) f k) k q := by
    unfold z v
    rw [grid_play',grid_play']
  refine ⟨k,q,R',S',P,Q,can,?_,?_⟩
  · refine ⟨next_active _ _ _ _,phase_next ne w.active (fun e => w.waiting e k ord) step,
      ?_,?_,?_,.inl (.inl w.da),fun r => .inl (.inl (w.db r)),
      fun x y => .inl (.inl (w.held x y)),fun i hi => w.inB _ hi.1,
      fun i hi => w.inD _ hi.1,?_,?_⟩
    · intro i
      rw [vacant]
      have old := w.gridB i
      have ka := ord.1.1
      unfold home at old ⊢
      unfold R' consume erase
      grind
    · intro i
      rw [vacant]
      have old := w.gridD i
      unfold far at old ⊢
      unfold S' consume erase
      grind
    · intro i other
      have h := w.still k i other
      rw [owner_after]
      exact fun a => a.elim h (fun t => nomatch t.1)
    · intro any i hi
      have now := w.active
      unfold phase at now
      exact ⟨w.waiting any i hi,by grind⟩
    · intro i hi
      by_cases ik : i=k
      · subst i
        have start := info.first
        have next := info.second
        have placed := info.played
        have cannot : ¬v.owner false k := w.still _ _ ord.1
        have withA : z.mark true k a := .inl (.inl info.mark)
        have withB : z.mark true k b := by
          by_cases both : R k ∧ S k
          · exact .inr ⟨rfl,rfl,by simp [q,both]⟩
          exact .inl (.inl (placed both))
        refine ⟨withA,?_,?_,fun _ => withB,?_⟩
        · rw [vacant]
          unfold erase R' S' consume q
          split <;> grind
        · rw [vacant]
          unfold erase R' S' consume q
          split <;> grind
        · intro noR noS
          have done : q=d := by
            unfold R' consume at noR
            unfold S' consume at noS
            unfold q
            grind
          have withD : z.mark true k d := .inr ⟨rfl,rfl,done.symm⟩
          exact .inr ⟨rfl,rfl,cannot,s.hit withA withB withD⟩
      have inv1 : R' i = R i := by unfold R' consume; apply propext; grind
      have inv2 : S' i = S i := by unfold S' consume; apply propext; grind
      rw [inv1,inv2]
      have ib := hi.1.2
      have id := hi.2
      exact keep_outer (w.outside i hi) (by grind) ik k q
  · have one := cost_cut R b f k (by grind)
    have two := cost_cut S d f k (by grind)
    have used : bit (f=b) + bit (f=d) = 1 := by unfold bit; split <;> split <;> grind
    unfold liveExits R' S'
    omega

end Attack

end
end Triples
