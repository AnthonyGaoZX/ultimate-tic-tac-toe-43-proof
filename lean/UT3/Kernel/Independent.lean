import UT3.Kernel.Census

/-! Choose all the replies at the first fork simultaneously, even for distinct histories leading to a single board. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Optimal
open Prefix Late Shift Three Cross Attack

variable {n t : Nat} {x : Bool} {z : Plain} {u : Board} {past rest plan : List Move}
    {A B D : Player} {m : Move}


variable {b d f g i j k p : Sq} {path : List Sq} {K : Sites} {m₁ m₂ m₃ m₄ : Move}

def Pick (wish : List Move → Move) : Player :=
  fun past => prefer (past.reverse ++ [wish past.reverse]) true 43 past

theorem Pick.good (wish : List Move → Move) (eq : 43=past.length+n)
    (can : Can n x z) (D : Player) : WonBy (Pick wish) D n x z past := by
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
    exact correct (x:=true) hm eq go

theorem Pick.optimal (wish : List Move → Move) :
    ∀ D, WonBy (Pick wish) D 43 true start [] := Pick.good wish rfl plain43.1

def Fixed : List Move → Nat → Bool → Board → Prop
  | [], n, x, u => ExactLeft n x u
  | m::ms, n, x, u =>
    ExactLeft n x u ∧ m∈u.moves ∧
    (x=true → 21<n → ∀ r, Best u (n-1) r → r=m) ∧
    Fixed ms (n-1) (!x) (u.play x m)

theorem Fixed.time (h : Fixed rest n x u) : ExactLeft n x u := by
  cases rest
  · exact h
  exact h.1

theorem guide (wish : List Move → Move) (len : rest.length+20=n)
    (num : 43=past.length+n) (pa : plan=past.reverse++rest)
    (last : ∀ pre r, plan=pre++[r] → wish pre=r)
    (t : Fixed rest n x u) :
    Track (Pick wish) (prefer plan false 42) rest x (view u) past := by
  induction rest generalizing n x u past with
  | nil => trivial
  | cons m ms ih =>
    simp only [List.length_cons] at len
    obtain ⟨current,legal,uniq,next⟩ := (Fixed.eq_2 ..).mp t
    obtain ⟨hx,ho⟩ := ExactLeft.live (by omega) current
    have leg : m∈(view u).moves := by rw [view_moves];exact legal
    have h : (view u).moves≠[] := List.ne_nil_of_mem leg
    have g := Fixed.time next
    refine ⟨hx,ho,h,?_,?_⟩
    · cases x
      · apply prefers (T:=42) (x:=false)
        refine ⟨?_,leg,?_⟩
        · rw [pa,List.getElem?_append_right (by simp)];simp
        simp only [good,Bool.false_eq_true,ite_false,← view_play legal,← plain_equiv]
        exact g.2 _ (by omega)
      have goodM : good true (n-1) (view u) m := by
        simp only [good,ite_true,← view_play legal,← plain_equiv]
        exact g.1
      by_cases more : 21<n
      · let y := Pick wish past (view u) h
        apply uniq rfl more y.val
        have le : y.val∈u.moves := by rw [← view_moves];exact y.property
        refine ⟨le,?_⟩
        rw [plain_equiv,view_play le]
        exact correct (x:=true) (plan:=past.reverse ++ [wish past.reverse]) h
          (by omega : 43=past.length+(n-1+1)) ⟨m,leg,goodM⟩
      have nil : ms=[] := List.length_eq_zero_iff.mp (by omega)
      subst ms
      have a := last past.reverse m pa
      apply prefers (x:=true) (plan:=past.reverse ++ [wish past.reverse]) (T:=43)
      refine ⟨?_,leg,?_⟩
      · rw [a,List.getElem?_append_right (by simp)];simp
      rw [show 43-(past.length+1)=n-1 by omega]
      exact goodM
    rw [← view_play legal]
    exact ih (by omega) (by simp only [List.length_cons];omega) (by simp [pa]) next

def PossibleFor (A : Player) (l : List Move) :=
  ∃ B : Player, (∀ C, ∀ n<43, ¬WonBy C B n true start []) ∧ Track A B l true start []

theorem follow (wish : List Move → Move) (len : plan.length=23)
    (last : ∀ pre r, plan=pre++[r] → wish pre=r) (t : Fixed plan 43 true empty) :
    PossibleFor (Pick wish) plan := by
  refine ⟨prefer plan false 42,?_,?_⟩
  · intro C n hn w
    exact delays (past:=[]) plan rfl (plain43.2 42 (by decide)) C
      (extend_observation _ _ (by omega : n≤42) w)
  rw [← view_start]
  exact guide wish (by omega) rfl rfl last t

#print axioms follow

end Optimal
end
end UT3.Kernel
