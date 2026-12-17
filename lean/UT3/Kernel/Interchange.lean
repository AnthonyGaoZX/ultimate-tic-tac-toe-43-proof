import UT3.Kernel.Choices

/-! When changing the order of independent exits, compare both the marks and the permanent owners. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Optimal
open Prefix Late Shift Three Cross Attack

variable {n t : Nat} {x : Bool} {z : Plain} {u : Board} {past rest plan : List Move}
    {A B D : Player} {m : Move}


variable {b d f g i j k p : Sq} {path : List Sq} {K : Sites} {m₁ m₂ m₃ m₄ : Move}

def Same (z y : Plain) := z.spot=y.spot ∧ z.owns=y.owns
variable {v w : Plain}

theorem Same.play (s : Same z v) (x : Bool) (m : Move) :
    z.play x m=v.play x m := by
  unfold Plain.play
  rw [s.1,s.2]

theorem same_refl (z : Plain) : Same z z := ⟨rfl,rfl⟩

theorem Same.trans (s : Same z v) (r : Same v w) : Same z w :=
  ⟨s.1.trans r.1,s.2.trans r.2⟩

theorem Same.symm (s : Same z v) : Same v z :=
  ⟨s.1.symm,s.2.symm⟩

theorem far {y : Bool} (ne : f≠g) :
    Same ((z.play x (f,i)).play y (g,j)) ((z.play y (g,j)).play x (f,i)) := by
  constructor
  · funext a p
    simp only [Plain.play];grind
  funext a
  by_cases e : a=f
  · subst a
    rw [preserve_owner _ _ _ _ _ ne]
    simp [Plain.play,ne]
  rw [preserve_owner _ _ _ _ _ e]
  simp [Plain.play,e]

def has (z : Plain) (x : Bool) (a : Sq) :=
  aligns (fun b => z.spot a b == color x)

theorem made (h : has z x f=true) : has (z.play x (f,i)) x f=true := by
  unfold has aligns at *
  obtain ⟨l,hl,a⟩ := List.any_eq_true.mp h
  apply List.any_eq_true.mpr
  refine ⟨l,hl,?_⟩
  simp only [Bool.and_eq_true,beq_iff_eq] at a ⊢
  simp only [Plain.play,a.1.1,a.1.2,a.2,ite_self,and_self]

theorem own_here (z : Plain) (x : Bool) (i j : Sq) :
    (z.play x (i,j)).owns i=
      if z.owns i≠0 then z.owns i else if has (z.play x (i,j)) x i then color x else 0 := by
  simp [Plain.play,has]

theorem own_pair (z : Plain) (x : Bool) (f i j : Sq) :
    ((z.play x (f,i)).play x (f,j)).owns f =
      if z.owns f≠0 then z.owns f else
        if has ((z.play x (f,i)).play x (f,j)) x f then color x else 0 := by
  rw [own_here,own_here]
  by_cases h : z.owns f≠0
  · simp [h]
  by_cases h' : has (z.play x (f,i)) x f=true
  · have g := made (i:=j) h'
    have p : color x≠0 := by cases x <;> decide
    simp [h,h',p,g]
  simp [h,h']

theorem together (z : Plain) (x : Bool) (f i j : Sq) :
    Same ((z.play x (f,i)).play x (f,j)) ((z.play x (f,j)).play x (f,i)) := by
  have point : ((z.play x (f,i)).play x (f,j)).spot =
      ((z.play x (f,j)).play x (f,i)).spot := by
    funext a p;simp only [Plain.play];grind
  refine ⟨point,?_⟩
  funext a
  by_cases hit : a=f
  · subst a
    rw [own_pair,own_pair]
    unfold has
    rw [point]
  simp only [preserve_owner _ _ _ _ _ hit]

theorem quartet {a c : Sq} (fne : f≠g) (fna : f≠a) :
    Same (answer (answer z f i g j) f k a c) (answer (answer z f k a c) f i g j) := by
  unfold answer putX putO
  rw [(far (z:=z.play false (f,i)) (x:=true) (y:=false) (i:=j) (j:=k) (Ne.symm fne)).play,
      (together z false f i k).play,
      (far (z:=z.play false (f,k)) (x:=true) (y:=false) (i:=c) (j:=i) (Ne.symm fna)).play]
  by_cases ga : g=a
  · subst a;exact together _ _ _ _ _
  exact far ga

#print axioms quartet


theorem swapO (z : Plain) (bd : b≠d) :
    answer (answer z b i d b) b j d d = answer (answer z b j d b) b i d d := by
  unfold answer putX putO
  rw [(far (z:=z.play false (b,i)) (x:=true) (y:=false) (i:=b) (j:=j) (Ne.symm bd)).play,
      (together z false b i j).play,
      (far (z:=z.play false (b,j)) (x:=true) (y:=false) (i:=b) (j:=i) (Ne.symm bd)).play]

def run : List Move → Bool → Plain → Plain
  | [],_,z => z
  | m::ms,x,z => run ms (!x) (z.play x m)

def board (l : List Move) := run l true start

theorem run_out {xs : List Move} (z : Plain) :
    run (returns path ++ xs) false z=run xs false (run (returns path) false z) := by
  induction path generalizing z with
  | nil => rfl
  | cons i is ih =>
    simp only [returns,List.cons_append,run,Bool.not_false,Bool.not_true]
    exact ih _

theorem same_start {q : List Sq} (perm : path.Perm q) (nc : 4∉path) (z : Plain) :
    Same (run (returns path) false z) (run (returns q) false z) := by
  induction perm generalizing z with
  | nil => exact same_refl _
  | cons j a ih =>
    exact ih (fun h => nc (List.mem_cons_of_mem _ h)) (answer z 4 j j 4)
  | swap i j l =>
    simp only [List.mem_cons,not_or] at nc
    have s := quartet (z:=z) (i:=j) (g:=j) (j:=4) (k:=i) (a:=i) (c:=4) nc.1 nc.2.1
    change Same (run (returns l) false (answer (answer z 4 j j 4) 4 i i 4))
      (run (returns l) false (answer (answer z 4 i i 4) 4 j j 4))
    cases l with
    | nil => exact s
    | cons h t =>
      simp only [returns,run]
      rw [s.play]
      exact same_refl _
  | trans a _ ih ig => exact (ih nc z).trans (ig (fun h => nc (a.mem_iff.mpr h)) z)


end Optimal
end
end UT3.Kernel
