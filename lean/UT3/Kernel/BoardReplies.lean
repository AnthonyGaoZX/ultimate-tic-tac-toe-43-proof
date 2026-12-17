import UT3.Kernel.Stationary

/-! Restrict X to policies with no history input. There is one free bit on each of the 48 boards. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Optimal
open Prefix Late Shift Three Cross Attack

variable {n t : Nat} {x : Bool} {z : Plain} {u : Board} {past rest plan : List Move}
    {A B D : Player} {m : Move}


variable {b d f g i j k p : Sq} {path : List Sq} {K : Sites} {m₁ m₂ m₃ m₄ : Move}

theorem reached (fixed : ByPosition A) (a : Track A B (plan++[m]) x z past)
    (tx : arrives x plan) :
    ∃ h, (A [] (run plan x z) h).val=m := by
  induction plan generalizing past x z with
  | nil =>
    have e : x=true := by cases x <;> simp_all [arrives]
    subst x
    obtain ⟨h,eq,_⟩ := a.2.2
    refine ⟨h,?_⟩
    change (A [] z h).val=m
    rw [fixed [] past];exact eq
  | cons r l ih =>
    exact ih a.2.2.choose_spec.2 (arrive tx)

def BoardTable (R : Plain → Option Move) :=
  ∃ A, OptimalX A ∧ ByPosition A ∧
    ∀ z m, R z=some m ↔ Location z ∧ ∃ h, (A [] z h).val=m

theorem filledBoards (R : Plain → Option Move) :
    BoardTable R ↔ Selected Allowed Location R := by
  constructor
  · rintro ⟨A,ha,stat,ok⟩
    constructor
    · rintro z ⟨l,h,rfl⟩
      obtain ⟨m,v,_⟩ := realized ha h
      obtain ⟨B,hb,t⟩ := v
      have eq := reached stat t (by simp [arrives,h.1])
      exact ⟨m,(ok _ _).mpr ⟨⟨l,h,rfl⟩,eq⟩,(allowed h).mpr ⟨A,B,ha,hb,t⟩⟩
    intro z no
    cases eq : R z with
    | none => rfl
    | some m => exact (no ((ok z m).mp eq).1).elim
  intro p
  let f := fun z => (R z).getD (4,4)
  have specified (z : Plain) (h : Location z) :
      R z=some (f z) ∧ (f z∈z.moves ∧ good true (43-(marks z+1)) z (f z)) := by
    obtain ⟨m,eq,l,g,rfl,a⟩ := p.1 z h
    obtain ⟨n,leg,w⟩ := atFork g a
    rw [n]
    have e : f (board l)=m := by simp [f,eq]
    rw [e]
    exact ⟨eq,leg,w⟩
  refine ⟨Local f,Local.optimal f,Local.byPosition f,?_⟩
  intro z m
  by_cases h : Location z
  · obtain ⟨eq,mv⟩ := specified z h
    have legal := List.ne_nil_of_mem mv.1
    simp only [Local,dite_eq_left mv,h,true_and,eq,Option.some.injEq]
    exact ⟨fun e => ⟨legal,e⟩,fun e => e.choose_spec⟩
  simp [h,p.2 _ h]

theorem positional : Count BoardTable (2^48) := by
  obtain ⟨ls,nd,len,h⟩ := positions
  have a : ∀ z∈ls, Count (Allowed z) 2 := by
    intro z p
    obtain ⟨l,g,rfl⟩ := (h z).mp p
    exact (pair_count g).congr (fun _ => (allowed g).symm)
  have c := counts Allowed ls nd a
  rw [len] at c
  exact c.congr (fun R => by simpa only [Selected,h] using (filledBoards R).symm)

#print axioms positional

end Optimal
end
end UT3.Kernel
