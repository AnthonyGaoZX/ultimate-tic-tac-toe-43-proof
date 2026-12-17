import UT3.Kernel.ForkCount

/-! Exactly two independent choices at each fork. Record the moves of an optimal opening strategy, ignoring its unrelated continuations. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Optimal
open Prefix Late Shift Three Cross Attack

variable {n t : Nat} {x : Bool} {z : Plain} {u : Board} {past rest plan : List Move}
    {A B D : Player} {m : Move}


variable {b d f g i j k p : Sq} {path : List Sq} {K : Sites} {m₁ m₂ m₃ m₄ : Move}

abbrev Record := List Move → Option Move

def IsTable (R : Record) : Prop :=
  ∃ A, OptimalX A ∧ ∀ l m, R l=some m ↔ Fork l ∧ PossibleFor A (l++[m])

def Selected {α : Type} (Q : α → Move → Prop) (P : α → Prop) (R : α → Option Move) : Prop :=
  (∀ l, P l → ∃ m, R l=some m ∧ Q l m) ∧ (∀ l, ¬P l → R l=none)

def Filled := Selected (fun l m => Achievable (l++[m]))

theorem tables (R : Record) : IsTable R ↔ Filled Fork R := by
  constructor
  · rintro ⟨A,ha,ok⟩
    constructor
    · intro l h
      obtain ⟨m,v,_⟩ := realized ha h
      refine ⟨m,(ok l m).mpr ⟨h,v⟩,?_⟩
      obtain ⟨B,hb,t⟩ := v
      exact ⟨A,B,ha,hb,t⟩
    intro l no
    cases eq : R l with
    | none => rfl
    | some m => exact (no ((ok l m).mp eq).1).elim
  intro z
  let f := fun l => (R l).getD (4,4)
  have cell (l : List Move) (h : Fork l) :
      R l=some (f l) ∧ Achievable (l++[f l]) := by
    obtain ⟨m,eq,a⟩ := z.1 l h
    simp [f,eq,a]
  obtain ⟨A,ha,g⟩ := simultaneous f (fun l h => (cell l h).2)
  refine ⟨A,ha,?_⟩
  intro l m
  by_cases h : Fork l
  · constructor
    · intro eq
      have e := Option.some.inj (eq.symm.trans (cell l h).1)
      subst m;exact ⟨h,g _ h⟩
    rintro ⟨_,t⟩
    rw [PossibleFor.unique h.1 t (g _ h)]
    exact (cell l h).1
  simp [h,z.2 _ h]

def amend {α : Type} (l : α) (m : Option Move) (R : α → Option Move) : α → Option Move :=
  fun i => if i=l then m else R i

theorem pair_count (h : Fork plan) :
    Count (fun m => Achievable (plan++[m])) 2 := by
  obtain ⟨r,s,ne,eq⟩ := only_two h
  exact ((Count.one r).union (Count.one s) (by grind)).congr (fun _ => (eq _).symm)

theorem counts {α : Type} (Q : α → Move → Prop) (lines : List α) (nd : lines.Nodup)
    (all : ∀ i∈lines, Count (Q i) 2) :
    Count (Selected Q (fun i => i∈lines)) (2^lines.length) := by
  induction lines with
  | nil =>
    rw [List.length_nil,Nat.pow_zero]
    apply (Count.one (fun _ : α => (none : Option Move))).congr
    intro R
    simp [Selected,funext_iff]
  | cons l ls ih =>
    obtain ⟨fresh,nodup⟩ := List.nodup_cons.mp nd
    have c := ih nodup (fun i hi => all i (List.mem_cons_of_mem _ hi))
    have p := all l (by simp)
    let F := fun m A => ∃ R, Selected Q (fun i => i∈ls) R ∧ amend l (some m) R=A
    have card : ∀ m, Q l m → Count (F m) (2^ls.length) := by
      intro m _
      apply c.map (amend l (some m))
      intro R S pr ps eq
      funext i
      by_cases h : i=l
      · subst i
        rw [pr.2 l fresh,ps.2 l fresh]
      simpa [amend,h] using congrFun eq i
    have dis : ∀ i j, Q l i → Q l j →
        ∀ R, F i R → F j R → i=j := by
      rintro i j _ _ R ⟨S,_,rfl⟩ ⟨T,_,eq⟩
      simpa [amend] using congrFun eq.symm l
    rw [List.length_cons,Nat.pow_succ,Nat.mul_comm]
    apply (sumUniform (F:=F) p card dis).congr
    intro R
    constructor
    · rintro ⟨m,w,S,z,rfl⟩
      constructor
      · intro i hi
        by_cases il : i=l
        · exact ⟨m,by simp [amend,il],il.symm ▸ w⟩
        obtain ⟨x,h,g⟩ := z.1 i (by simpa [il] using hi)
        exact ⟨x,by simp [amend,il,h],g⟩
      intro i ni
      simp only [List.mem_cons,not_or] at ni
      exact (ite_eq_right ni.1).trans (z.2 i ni.2)
    intro z
    obtain ⟨m,eq,v⟩ := z.1 l (by simp)
    refine ⟨m,v,amend l none R,⟨?_,?_⟩,?_⟩
    · intro i hi
      have ne : i≠l := by grind
      simpa [amend,ne] using z.1 i (List.mem_cons_of_mem _ hi)
    · intro i ni
      by_cases e : i=l
      · exact ite_eq_left e
      exact (ite_eq_right e).trans (z.2 _ (by simp [e,ni]))
    funext i
    by_cases il : i=l <;> simp [amend,il,eq]

theorem choices : Count IsTable (2^483840) := by
  obtain ⟨ls,nd,len,h⟩ := forkCount
  have c := counts (fun l m => Achievable (l++[m])) ls nd
    (fun l g => pair_count ((h l).mp g))
  rw [len] at c
  exact c.congr (fun R => by simpa only [Filled,h] using (tables R).symm)

#print axioms choices

end Optimal
end
end UT3.Kernel
