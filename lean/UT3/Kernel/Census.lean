import UT3.Kernel.Totals

/-! Count physical histories attained by complete optimal strategies. No permutation of the first eight exits is identified with another. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Optimal
open Prefix Late Shift Three Cross Attack

variable {n t : Nat} {x : Bool} {z : Plain} {u : Board} {past rest plan : List Move}
    {A B D : Player} {m : Move}


variable {b d f g i j k p : Sq} {path : List Sq} {K : Sites} {m₁ m₂ m₃ m₄ : Move}

def row (b : Sq) (l : List Move) :=
  ∃ js, Tuples (others 4 b) 7 js ∧ ∃ ms, Last7 b (opp b) ms ∧
      (4,4)::(returns js ++ (4,b)::(b,b)::ms)=l

theorem joint {q : List Sq} (same : path.length=q.length)
    (eq : (4,4)::(returns path ++ (4,b)::(b,b)::plan) =
      (4,4)::(returns q ++ (4,d)::(d,d)::rest)) : path=q ∧ b=d := by
  have go := (List.cons.inj eq).2
  clear eq
  induction path generalizing q with
  | nil =>
    cases q with
    | nil => simp [returns] at go;exact ⟨rfl,go.1⟩
    | cons x q => simp at same
  | cons j js ih =>
    cases q with
    | nil => simp at same
    | cons i is =>
      simp only [List.length_cons,Nat.succ.injEq] at same
      simp only [returns,List.cons_append,List.cons.injEq] at go
      have e : j=i := congrArg Prod.snd go.1
      obtain ⟨a,y⟩ := ih same go.2.2
      exact ⟨by rw [e,a],y⟩

theorem rowSize (b4 : b≠4) : Count (row b) (5040*perExit b) := by
  have seven := num_others (Ne.symm b4)
  have z : Count (Tuples (others 4 b) 7) 5040 := tuples seven
  let F := fun js l => ∃ ms, Last7 b (opp b) ms ∧
    (4,4)::(returns js ++ (4,b)::(b,b)::ms)=l
  have c : ∀ js, Tuples (others 4 b) 7 js → Count (F js) (perExit b) := by
    intro js _
    have a := (counted7 b4).before ((4,4)::(returns js ++ [(4,b),(b,b)]))
    exact a.congr (by simp [F])
  apply sumUniform (F:=F) z c
  rintro js qs h g l ⟨ms,_,rfl⟩ ⟨rs,_,eq⟩
  exact (joint (g.1.trans h.1.symm) eq).1.symm

theorem total : Count Book24 70882560 := by
  let Y := fun b : Sq => b≠4
  have a : ∀ b, Y b → Count (row b) (5040*perExit b) := fun _ e => rowSize e
  have dis : ∀ b d, Y b → Y d → ∀ x, row b x → row d x → b=d := by
    rintro b d _ _ x ⟨js,p,ms,_,rfl⟩ ⟨qs,q,rs,_,eq⟩
    exact (joint (q.1.trans p.1.symm) eq).2.symm
  have r := sum9 Y row _ a dis
  have num : sumOver Y (fun b => 5040*perExit b)=70882560 := by
    simp [sumOver,tally,Y,perExit];decide
  rw [num] at r
  apply r.congr
  intro l
  constructor
  · rintro ⟨b,b4,js,⟨len,nd,sub⟩,ms,ok,rfl⟩
    exact ⟨js,b,opp b,ms,nd,fun h => (sub _ h).1 rfl,len,b4,opp_sum b,
      fun h => (sub _ h).2 rfl,ok,rfl⟩
  rintro ⟨js,b,d,ms,nd,nc,len,b4,sum,fresh,ok,rfl⟩
  have eq : d=opp b := Fin.ext (Nat.add_left_cancel (sum.trans (opp_sum b).symm))
  subst d
  exact ⟨b,b4,js,⟨len,nd,by unfold others;grind⟩,ms,ok,rfl⟩

theorem histories : Count (fun l => l.length=24 ∧ Achievable l) 70882560 :=
  total.congr (fun _ => book24.symm)

#print axioms histories

end Optimal
end
end UT3.Kernel
