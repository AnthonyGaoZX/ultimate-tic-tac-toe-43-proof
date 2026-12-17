import Triples.Geometry
import Triples.Lock
import VisitControl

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

/- A routing guarantee supplies a continuation even if X is allowed
to claim success early. The early prefix has weakly fewer visits. -/

variable {n : Nat} {e : GridV Sq} {g d : Option Sq} {P : GoalV Sq}
  {G : List Sq → Prop} {p : Sq}

theorem outcome (keep : VisitControl.Keep n e d G) : ∃ l, G l := by
  induction n generalizing d e G with
  | zero => exact ⟨[],keep⟩
  | succ n ih =>
    rw [VisitControl.Keep] at keep
    obtain ⟨i,j,may,arc⟩ := keep.1
    rcases keep.2 i j may arc with ⟨_,ok⟩|⟨q,r,_,_,tail⟩
    · exact ⟨[i],ok⟩
    obtain ⟨l,hl⟩ := ih tail
    exact ⟨i::l,hl⟩

def visits : List Sq → Profile
  | [] => nilV
  | i::l => add i (visits l)

theorem aim_may {i : Sq} (h : allows (aim e p) i) : VisitControl.May e (some p) i := by
  unfold allows aim at h
  by_cases full : emptyRow e p
  · exact .inr (.inr ⟨p,rfl,fun ⟨j,hj⟩ => full j hj⟩)
  exact .inr (.inl (by simpa [full] using h))

theorem may_aim {i : Sq} (h : VisitControl.May e (some p) i) :
    allows (aim e p) i := by
  by_cases full : emptyRow e p
  · exact .inl (aim_empty full)
  obtain ⟨k,hk⟩ : ∃ k, e p k := Classical.byContradiction fun no =>
    full (fun k z => no ⟨k,z⟩)
  exact .inr (by rw [h.unique ⟨k,hk⟩, aim_open hk])

theorem meet (play : Race n e g P) (keep : VisitControl.Keep n e d G)
    (agree : ∀ i, allows g i → VisitControl.May e d i) :
    ∃ v l, P v ∧ G l ∧ ∀ i, v i ≤ visits l i := by
  induction n generalizing e g P d G with
  | zero => exact ⟨nilV,[],play,keep,by simp [visits]⟩
  | succ n ih =>
    rcases play.open with stop|⟨i,j,ok,arc,next⟩
    · obtain ⟨l,hl⟩ := outcome keep
      exact ⟨nilV,l,stop,hl,by simp [nilV]⟩
    rw [VisitControl.Keep] at keep
    rcases keep.2 i j (agree i ok) arc with ⟨last,goal⟩|⟨q,r,can,free,tail⟩
    · exact ⟨add i nilV,[i],next.1 last,goal,by simp [visits]⟩
    have reply := next.2 q r (may_aim can) free
    obtain ⟨v,l,hv,hl,bound⟩ := ih reply tail (fun _ a => aim_may a)
    refine ⟨add i v,i::l,hv,hl,?_⟩
    intro k
    simp only [visits,add]
    exact Nat.add_le_add_right (bound k) _

theorem meet_free (play : Replies n e none P) (send : VisitControl.Send n e none G) :
    ∃ v l, P v ∧ G l ∧ ∀ i, v i ≤ visits l i := by
  rcases send with ⟨last,ok⟩|⟨q,r,_,arc,keep⟩
  · exact ⟨nilV,[],play.1 last,ok,by simp [visits]⟩
  exact meet (play.2 q r (allows_free q) arc) keep (fun _ a => aim_may a)

theorem visits_off {i : Sq} {l : List Sq} (outside : i ∉ l) : visits l i=0 := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp at outside
    rw [visits, add_other outside.1, ih outside.2]

theorem visits_bound {l : List Sq} (nd : l.Nodup) (i : Sq) : visits l i ≤ 1 := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons j l ih =>
    obtain ⟨out,tail⟩ := List.nodup_cons.mp nd
    by_cases q : i=j
    · subst j
      simp [visits,visits_off out]
    rw [visits,add_other q]
    exact ih tail

theorem visits_common {l : List Sq} {k : Nat} {i : Sq} (np : i≠p) :
    visits (List.replicate k p ++ l) i = visits l i := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.replicate_succ,List.cons_append,visits,add_other np,ih]

def members (S : Sites) := VisitControl.select S Table.points
@[simp] theorem mem_members (S : Sites) (i : Sq) : i∈members S ↔ S i := by
  simp [members,Table.mem]

theorem members_nodup (S : Sites) : (members S).Nodup :=
  List.filter_sublist.nodup Table.nodup

theorem members_size (S : Sites) : (members S).length = size S := by
  unfold members size tally
  generalize Table.points (V:=Sq) = l
  induction l with
  | nil => rfl
  | cons i l ih =>
    by_cases hi : S i <;> simp [VisitControl.select_cons,hi,ih,Nat.add_comm]

end
end Triples
