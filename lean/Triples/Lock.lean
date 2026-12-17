import Triples.Spread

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
local notation "M" => (Table.extra (V:=Sq) + 4)

def inc (p : Sq) (k : Nat) (v : Profile) : Profile :=
  fun i => v i + (if i=p then k else 0)
def wait (B : Goal) (p : Sq) (k : Nat) : Goal := fun v => B (inc p k v)
def Alone (p : Sq) (v : Profile) : Prop := ∀ i, i≠p → v i = 0
def strip (e : Grid) (p : Sq) : Grid := fun i j => e i j ∧ i≠p ∧ j≠p
def both (e : Grid) (p q : Sq) := erase (erase e p q) q p
def clip (e : Grid) (p : Sq) (T : Sites) : Grid :=
  fun i j => e i j ∧ ¬(i=p ∧ T j) ∧ ¬(j=p ∧ T i)

@[simp] theorem inc_here (p : Sq) (k : Nat) (v : Profile) :
    inc p k v p = v p + k := by simp [inc]
theorem inc_other {p i : Sq} (h : i≠p) (k : Nat) (v : Profile) :
    inc p k v i = v i := by simp [inc,h]
@[simp] theorem wait_zero (B : Goal) (p : Sq) : wait B p 0 = B := by
  unfold wait
  have h (v : Profile) : inc p 0 v = v := by funext i; simp [inc]
  simp [h]
theorem wait_more (B : Goal) (p : Sq) (k : Nat) :
    wait (shift B p) p k = wait B p (k+1) := by
  have eq (v : Profile) : add p (inc p k v) = inc p (k+1) v := by
    funext i
    by_cases e : i=p <;> simp [inc,add,e,Nat.add_assoc]
  funext v
  exact congrArg B (eq v)

theorem Alone.add {v : Profile} {p : Sq} (h : Alone p v) :
    Alone p (Triples.add p v) :=
  fun i hi => (add_other hi _).trans (h i hi)

theorem lock {n : Nat} {e : Grid} {p : Sq} {B : Goal} (used : ¬e p p)
    (mirror : ∀ q, e p q ↔ e q p)
    (play : Race n e (aim e p) B) :
    (∃ v, B v ∧ Alone p v) ∨
    (size (e p) ≤ n ∧ Race (n - size (e p)) (strip e p) none (wait B p (size (e p)))) := by
  induction n generalizing e B with
  | zero => exact .inl ⟨nilV,play,fun _ _ => rfl⟩
  | succ n ih =>
    by_cases full : emptyRow e p
    · right
      rw [size_zero full,Nat.sub_zero,wait_zero]
      have rest : strip e p = e := by
        apply grid_eq
        unfold strip
        intro i j
        constructor
        · exact fun h => h.1
        intro h
        refine ⟨h,?_,?_⟩
        · grind [emptyRow]
        · intro z; subst j; exact full i ((mirror i).mpr h)
      rw [rest]
      rw [aim_empty full] at play
      exact ⟨Nat.zero_le _,play⟩
    have ap : aim e p = some p := ite_eq_right full
    rw [ap] at play
    rcases play.at with stop|⟨q,hq,O⟩
    · exact .inl ⟨nilV,stop,fun _ _ => rfl⟩
    have ne : p≠q := by grind
    have back : erase e p q q p := ⟨(mirror q).mp hq,by grind⟩
    let w := both e p q
    have hm : ∀ r, w p r ↔ w r p := by
      unfold w both erase
      grind
    have blocked : ¬w p p := by unfold w both erase; grind
    rcases ih blocked hm (O.here back) with ⟨v,hv,ha⟩|⟨low,tail⟩
    · exact .inl ⟨add p v,hv,ha.add⟩
    right
    have eq : size (e p) = size (w p) + 1 := by
      have r : size (w p) = size (fun i => e p i ∧ i≠q) := by
        apply size_eq
        unfold w both erase
        grind
      rw [r,drop_eq hq]
    have clear : strip w p = strip e p := by
      apply grid_eq
      unfold strip w both erase
      grind
    rw [eq,Nat.succ_sub_succ]
    rw [clear,wait_more] at tail
    exact ⟨by omega,tail⟩

theorem locked {n : Nat} {e : Grid} {p : Sq} (used : ¬e p p)
    (mirror : ∀ q, e p q ↔ e q p) (time : n ≤ size (e p)) :
    Secure n e (aim e p) (Alone p) := by
  intro B play
  rcases lock used mirror play with ok|⟨leq,tail⟩
  · exact ok
  rw [show n - size (e p) = 0 by omega, Race] at tail
  exact ⟨inc p (size (e p)) nilV,tail,fun i hi => by simp [inc,hi,nilV]⟩

/-- A single exception to pairing. If X uses it, record the set of
previous trips. Neither the order nor a local capture matters. -/
theorem sweep {n : Nat} {e : Grid} {p z : Sq} {B : Goal} (used : ¬e p p)
    (out : e p z) (mirror : ∀ q, q≠z → e p q → e q p)
    (play : Race n e (some p) B) :
    (∃ v, B v ∧ Alone p v) ∨
    (∃ D : Sites, (∀ i, D i → i≠z ∧ e p i) ∧ size D + 1 ≤ n ∧
      Replies (n - (size D + 1)) (erase (clip e p D) p z)
        (aim (erase (clip e p D) p z) z) (wait B p (size D + 1))) := by
  induction n generalizing e B with
  | zero => exact .inl ⟨nilV,play,fun _ _ => rfl⟩
  | succ n ih =>
    rcases play.at with stop|⟨q,hq,O⟩
    · exact .inl ⟨nilV,stop,fun _ _ => rfl⟩
    by_cases h : q=z
    · subst q
      refine .inr ⟨fun _ => False,by simp,?_,?_⟩
      · rw [size_none]; omega
      have hc : clip e p (fun _ => False) = e := by apply grid_eq; simp [clip]
      rw [hc,size_none,Nat.succ_sub_succ,Nat.sub_zero]
      exact O
    have ne : p≠q := by grind
    have back : erase e p q q p := ⟨mirror _ h hq,by grind⟩
    let w := both e p q
    have stay : w p z := by unfold w both erase; grind
    have hm : ∀ r, r≠z → w p r → w r p := by
      unfold w both erase
      grind
    have blocked : ¬w p p := by unfold w both erase; grind
    have again : Race n w (some p) (shift B p) :=
      O.next back ⟨z,stay⟩
    rcases ih blocked stay hm again with ⟨v,hv,ha⟩|⟨D,sub,leq,tail⟩
    · exact .inl ⟨add p v,hv,ha.add⟩
    right
    have absent : ¬D q := fun dq => (sub _ dq).2.1.2 ⟨rfl,rfl⟩
    refine ⟨fun i => D i ∨ i=q,?_,?_,?_⟩
    · intro r hr
      rcases hr with d|rfl
      · exact ⟨(sub _ d).1,(sub _ d).2.1.1⟩
      · exact ⟨h,hq⟩
    · rw [insert_eq absent]; omega
    have clear : clip e p (fun i => D i ∨ i=q) = clip w p D := by
      apply grid_eq
      unfold clip w both erase
      grind
    rw [clear,insert_eq absent,Nat.succ_sub_succ]
    rw [wait_more] at tail
    exact tail


end
end Triples
