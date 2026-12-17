import UT3.Kernel.TablePlay

/-! Extend any one line that preserves the deadline to two strategies optimal against arbitrary opponents. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Optimal
open Prefix

variable {n t : Nat} {x : Bool} {z : Plain} {u : Board} {past rest plan : List Move}
    {A B D : Player} {m : Move}


def Wants (plan past : List Move) (x : Bool) (T : Nat) (z : Plain) (m : Move) :=
  plan[past.length]?=some m ∧ m∈z.moves ∧ good x (T-(past.length+1)) z m

def prefer (plan : List Move) (x : Bool) (T : Nat) : Player :=
  fun past z h =>
    if yes : ∃ m, Wants plan past x T z m then
      ⟨yes.choose,yes.choose_spec.2.1⟩
    else best x (T-(past.length+1)) z h

theorem prefers {T : Nat} (h : z.moves≠[]) (w : Wants plan past x T z m) :
    (prefer plan x T past z h).val=m := by
  have yes : ∃ m, Wants plan past x T z m := ⟨m,w⟩
  simp only [prefer,dite_eq_left yes]
  exact Option.some.inj (yes.choose_spec.1.symm.trans w.1)

theorem correct {T : Nat} (h : z.moves≠[]) (eq : T=past.length+(n+1))
    (p : ∃ m ∈ z.moves, good x n z m) :
    good x n z (prefer plan x T past z h).val := by
  have left : T-(past.length+1)=n := by omega
  unfold prefer
  split
  · rename_i yes
    exact left ▸ yes.choose_spec.2.2
  rw [left]
  exact best_good h p

theorem wins {T : Nat} (plan : List Move) (ht : T=past.length+n) (can : Can n x z)
    (D : Player) : WonBy (prefer plan true T) D n x z past := by
  induction n generalizing x z past with
  | zero => exact can
  | succ n ih =>
    rw [Can] at can
    rw [WonBy]
    rcases can with win|⟨ho,hm,go⟩
    · exact .inl win
    refine .inr ⟨ho,hm,ih (by simp only [List.length_cons];omega) ?_⟩
    cases x
    · exact go _ (D past z hm).property
    exact correct (x:=true) hm ht go

theorem delays {T : Nat} (plan : List Move) (ht : T=past.length+n) (no : ¬Can n x z)
    (C : Player) : ¬WonBy C (prefer plan false T) n x z past := by
  induction n generalizing x z past with
  | zero => exact no
  | succ n ih =>
    rw [Can] at no
    rw [WonBy]
    rintro (won|⟨ho,hm,go⟩)
    · exact no (.inl won)
    refine ih (by simp only [List.length_cons];omega) ?_ go
    cases x
    · have p : ∃ m ∈ z.moves, good false n z m := by
        apply Classical.byContradiction
        intro bad
        apply no
        refine .inr ⟨ho,hm,?_⟩
        intro m mem
        exact Classical.byContradiction (fun nh => bad ⟨m,mem,nh⟩)
      exact correct hm ht p
    intro ha
    exact no (.inr ⟨ho,hm,(C past z hm).val,(C past z hm).property,ha⟩)

theorem Stays.exact (t : Stays rest n x u) : ExactLeft n x u := by
  cases rest
  · exact t
  exact t.1

theorem ExactLeft.live (hn : 0<n) (t : ExactLeft n x u) :
    (view u).won true=false ∧ (view u).won false=false := by
  have clean : (view u).won true=false := by
    apply Bool.eq_false_iff.mpr
    exact t.2 0 hn
  refine ⟨clean,?_⟩
  have w := (plain_equiv _ _ _).mp t.1
  cases n with
  | zero => omega
  | succ n =>
    rw [Can] at w
    exact (w.resolve_left (by simp [clean])).1


theorem track (len : rest.length<n) (num : 43=past.length+n)
    (pa : plan=past.reverse ++ rest) (t : Stays rest n x u) :
    Track (prefer plan true 43) (prefer plan false 42) rest x (view u) past := by
  induction rest generalizing n x u past with
  | nil => trivial
  | cons m ms ih =>
    simp only [List.length_cons] at len
    obtain ⟨current,legal,next⟩ := (Stays.eq_2 ..).mp t
    obtain ⟨hx,ho⟩ := ExactLeft.live (by omega) current
    have leg : m∈(view u).moves := by rw [view_moves];exact legal
    have h : (view u).moves≠[] := List.ne_nil_of_mem leg
    have here : plan[past.length]?=some m := by
      rw [pa,List.getElem?_append_right (by simp)]
      simp
    have g := Stays.exact next
    refine ⟨hx,ho,h,?_,?_⟩
    · cases x
      · apply prefers (T:=42) (x:=false)
        refine ⟨here,leg,?_⟩
        simp only [good,Bool.false_eq_true,ite_false,← view_play legal,← plain_equiv]
        exact g.2 _ (by omega)
      apply prefers (T:=43) (x:=true)
      refine ⟨here,leg,?_⟩
      simp only [good,ite_true,← view_play legal,← plain_equiv]
      rw [show 43-(past.length+1)=n-1 by omega]
      exact g.1
    rw [← view_play legal]
    exact ih (by omega) (by simp only [List.length_cons];omega) (by simp [pa]) next

theorem optimal_path (ht : rest.length<43) :
    Achievable rest ↔ Stays rest 43 true empty := by
  refine ⟨achievable_stays ht,?_⟩
  intro t
  refine ⟨prefer rest true 43,prefer rest false 42,wins rest rfl plain43.1,?_,?_⟩
  · intro C n hn w
    exact delays (past:=[]) rest rfl (plain43.2 42 (by decide)) C (extend_observation _ _ (by omega : n≤42) w)
  rw [← view_start]
  exact track ht rfl rfl t

#print axioms optimal_path


end Optimal
end
end UT3.Kernel
