import UT3.Kernel.Boards

/-! A player depending only on the board. The turn number is the sum of the occupied cells. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Optimal
open Prefix Late Shift Three Cross Attack

variable {n t : Nat} {x : Bool} {z : Plain} {u : Board} {past rest plan : List Move}
    {A B D : Player} {m : Move}


variable {b d f g i j k p : Sq} {path : List Sq} {K : Sites} {m₁ m₂ m₃ m₄ : Move}

def occupied (z : Plain) (p : Sq) := size (fun q => z.spot p q≠0)

def marks (z : Plain) := tally (occupied z)

theorem zeroMarks : marks start=0 := by simp [marks,occupied,size,tally,start]

theorem stepMarks (x : Bool) (h : m∈z.moves) : marks (z.play x m)=marks z+1 := by
  rcases m with ⟨f,i⟩
  have vac := (Attack.legal.mp h).2
  have z0 : ¬ (fun q => z.spot f q≠0) i := fun h => h vac
  have col : color x≠0 := by cases x <;> decide
  have here : occupied (z.play x (f,i)) f=occupied z f+1 := by
    unfold occupied
    rw [← insert_eq z0]
    apply size_eq
    intro q
    simp only [Plain.play]
    by_cases qi : q=i <;> simp [qi,col]
  unfold marks
  rw [← bit_unit f,← tally_plus]
  apply congrArg tally
  funext a
  by_cases af : a=f
  · subst a
    simp [here]
  simp [occupied,Plain.play,af]

def ByPosition (A : Player) := ∀ j k : List Move, A j=A k

def Local (f : Plain → Move) : Player :=
  fun _ z h =>
    if ok : f z ∈ z.moves ∧ good true (43-(marks z+1)) z (f z) then ⟨f z,ok.1⟩
    else best true (43-(marks z+1)) z h

theorem Local.byPosition (f : Plain → Move) : ByPosition (Local f) := fun _ _ => rfl

theorem Local.wins (f : Plain → Move) (num : 43=marks z+n)
    (can : Can n x z) (D : Player) : WonBy (Local f) D n x z past := by
  induction n generalizing x z past with
  | zero => exact can
  | succ n ih =>
    rw [Can] at can
    rw [WonBy]
    rcases can with win|⟨ho,hm,go⟩
    · exact .inl win
    refine .inr ⟨ho,hm,ih ?_ ?_⟩
    · rw [stepMarks _ (Subtype.property _)]
      omega
    cases x
    · exact go _ (D past z hm).property
    simp only [ite_true,Local,show 43-(marks z+1)=n by omega]
    split
    · rename_i ok;exact ok.2
    exact best_good (x:=true) hm go

theorem Local.optimal (f : Plain → Move) : OptimalX (Local f) :=
  Local.wins f (by rw [zeroMarks]) plain43.1

def arrives (x : Bool) (l : List Move) := if x then l.length%2=0 else l.length%2=1

theorem arrive {l : List Move} (tx : arrives x (m::l)) : arrives (!x) l := by
  unfold arrives at *
  rw [List.length_cons] at tx
  cases x <;> simp only [Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false] at tx ⊢ <;> omega

theorem state23 (eq : n=plan.length+21) (tx : arrives x plan)
    (s : Stays (plan++[m]) n x u) :
    let y := run plan x (view u)
    marks y=marks (view u)+plan.length ∧ m∈y.moves ∧ good true 20 y m := by
  induction plan generalizing n x u with
  | nil =>
    have e : x=true := by cases x <;> simp_all [arrives]
    subst x
    have r : n=21 := eq
    subst n
    have leg : m∈u.moves := s.2.1
    simp only [run,List.length_nil,Nat.add_zero,true_and,view_moves,good,ite_true,
      ← view_play leg,← plain_equiv]
    exact ⟨leg,s.2.2.exact.1⟩
  | cons r l ih =>
    have leg : r∈u.moves := s.2.1
    have p : r∈(view u).moves := by rw [view_moves];exact leg
    rw [List.length_cons] at eq
    have a := ih (n:=n-1) (by omega) (arrive tx) s.2.2
    rw [view_play leg,stepMarks x p] at a
    exact ⟨a.1.trans (by rw [List.length_cons];omega),a.2⟩

theorem atFork (h : Fork plan) (ok : Achievable (plan++[m])) :
    marks (board plan)=22 ∧ m∈(board plan).moves ∧ good true 20 (board plan) m := by
  have len := h.1
  have s := (optimal_path (by simp [len])).mp ok
  have a := state23 (plan:=plan) (by omega) (by simp [arrives,len]) s
  rw [view_start,zeroMarks,Nat.zero_add,len] at a
  exact a

#print axioms Local.optimal

end Optimal
end
end UT3.Kernel
