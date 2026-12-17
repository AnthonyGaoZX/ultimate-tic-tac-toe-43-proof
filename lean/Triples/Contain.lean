import Triples.Core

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

/- In each round, at most one nonloop exit disappears at any vertex. -/
variable {e : GridV Sq} {Z T : SetV Sq} {i j k : Sq} {n h : Nat}

def exitsTo (e : Grid) (T : Sites) (i : Sq) :=
  size (fun p => e i p ∧ T p ∧ p≠i)

theorem fewer (e : Grid) (T : Sites) (i j k q : Sq) :
    exitsTo e T q ≤ exitsTo (erase (erase e i j) j k) T q + 1 := by
  let p := if q=j then k else j
  have bound := drop_le (fun r => e q r ∧ T r ∧ r≠q) p
  apply Nat.le_trans bound
  apply Nat.add_le_add_right
  apply size_mono
  unfold p erase
  grind

theorem enough {q : Sq} (e : Grid) (full : ∀ p, T p → e q p) :
    size T ≤ exitsTo e T q + 1 := by
  apply Nat.le_trans (drop_le T q)
  apply Nat.add_le_add_right
  exact size_mono (fun i hi => ⟨full i hi.1,hi⟩)

theorem contain {p : Sq} (inside : T p) (sub : ∀ i, T i → Z i)
    (closed : ∀ i j, e i j → Z j)
    (room : ∀ i, Z i → n ≤ exitsTo e Z i)
    (targets : ∀ i, Z i → n ≤ exitsTo e T i + 1) :
    Secure n e (some p) (Within T) := by
  intro B play
  induction n generalizing B e p with
  | zero => exact ⟨nilV,play,by simp [Within,nilV]⟩
  | succ n ih =>
    rcases play.at with stop|⟨j,move,reply⟩
    · exact ⟨nilV,stop,by simp [Within,nilV]⟩
    by_cases done : n=0
    · exact ⟨add p nilV,reply.1 done,Within.add (by simp [Within,nilV]) inside⟩
    have len := targets j (closed _ _ move)
    obtain ⟨k,arc,tk,kj⟩ := pick (S:=fun i => e j i ∧ T i ∧ i≠j)
      (show 0 < exitsTo e T j by omega)
    let f := erase (erase e p j) j k
    have room' (i) (h : Z i) : n ≤ exitsTo f Z i := by
      have := fewer e Z p j k i
      have := room i h
      unfold f
      omega
    have reach (i) (h : Z i) : n ≤ exitsTo f T i + 1 := by
      have := fewer e T p j k i
      have := targets i h
      unfold f
      omega
    obtain ⟨r,out,_⟩ := pick (S:=fun i => f k i ∧ Z i ∧ i≠k)
      (show 0 < exitsTo f Z k from Nat.lt_of_lt_of_le (by omega) (room' _ (sub _ tk)))
    have next : Race n f (some k) (shift B p) := reply.next ⟨arc,by grind⟩ ⟨r,out⟩
    obtain ⟨v,hv,ok⟩ := ih tk (fun i j h => closed i j h.1.1) room' reach _ next
    exact ⟨add p v,hv,ok.add inside⟩

end
end Triples
