import UT3.Kernel.Location

/-! The 483,840 forks lead to precisely 48 different complete boards. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Optimal
open Prefix Late Shift Three Cross Attack

variable {n t : Nat} {x : Bool} {z : Plain} {u : Board} {past rest plan : List Move}
    {A B D : Player} {m : Move}


variable {b d f g i j k p : Sq} {path : List Sq} {K : Sites} {m₁ m₂ m₃ m₄ : Move}

def Here (b k : Sq) (z : Plain) : Prop :=
  ∃ js, Tuples (others 4 b) 7 js ∧ on22 js b (opp b) k=z

def Location (z : Plain) : Prop := ∃ l, Fork l ∧ board l=z

def Allowed (z : Plain) (m : Move) : Prop :=
  ∃ l, Fork l ∧ board l=z ∧ Achievable (l++[m])

theorem opposite (b4 : b≠4) : Opposite b (opp b) :=
  (opposites _ _).mpr ⟨b4,opp_sum b⟩

theorem disjoint {a r : Sq} (b4 : b≠4) (a4 : a≠4)
    (wk : ordinary b (opp b) k) (wr : ordinary a (opp a) r)
    (h : Here b k z) (g : Here a r z) : b=a ∧ k=r := by
  obtain ⟨js,t,rfl⟩ := h
  obtain ⟨qs,s,e⟩ := g
  exact (position_iff (opposite b4) (opposite a4) t s wk wr).mp e.symm

theorem present (b4 : b≠4) :
    ∃ js, Tuples (others 4 b) 7 js := by
  have sz := num_others (Ne.symm b4)
  obtain ⟨l,_,len,all⟩ := tuples sz
  have pos : l.length>0 := len ▸ (by decide : fact 7>0)
  exact ⟨l.head (List.ne_nil_of_length_pos pos),(all _).mp (List.head_mem _)⟩

theorem singly (b4 : b≠4) : Count (Here b k) 1 := by
  obtain ⟨js,t⟩ := present b4
  apply (Count.one (on22 js b (opp b) k)).congr
  intro z
  constructor
  · rintro rfl
    exact ⟨js,t,rfl⟩
  rintro ⟨q,v,rfl⟩
  unfold on22;rw [eq17 b4 v t]

theorem located (h : Fork plan) :
    ∃ b k, b≠4 ∧ ordinary b (opp b) k ∧ Here b k (board plan) ∧
      ∀ m, Achievable (plan++[m]) ↔ m=(k,b) ∨ m=(k,opp b) := by
  obtain ⟨b,b4,js,t,k,wk,o⟩ := toRow.mp h
  have op := opposite b4
  have common {i j : Sq} (order : i=4 ∧ j=opp b ∨ i=opp b ∧ j=4)
      (eq : plan=spine js b (opp b) i j k) :
      Here b k (board plan) ∧ ∀ m, Achievable (plan++[m]) ↔ m=(k,b) ∨ m=(k,opp b) := by
    subst plan
    obtain ⟨e,no⟩ := make op t wk order
    refine ⟨⟨js,t,(spine_at op order).symm⟩,?_⟩
    intro m
    rw [e.options,options23,ite_eq_right no]
  exact ⟨b,k,b4,wk,o.elim (common (.inl ⟨rfl,rfl⟩)) (common (.inr ⟨rfl,rfl⟩))⟩

theorem board_id : Location z ↔
    ∃ b, firstK 4 b ∧ ∃ k, ordinary b (opp b) k ∧ Here b k z := by
  constructor
  · rintro ⟨l,h,rfl⟩
    obtain ⟨b,k,b4,wk,r,_⟩ := located h
    exact ⟨b,b4,k,wk,r⟩
  rintro ⟨b,b4,k,wk,js,t,rfl⟩
  refine ⟨spine js b (opp b) 4 (opp b) k,toRow.mpr ⟨b,b4,js,t,k,wk,.inl rfl⟩,?_⟩
  exact spine_at (opposite b4) (.inl ⟨rfl,rfl⟩)

theorem allowed (s : Fork plan) : Allowed (board plan) m ↔ Achievable (plan++[m]) := by
  refine ⟨?_,fun h => ⟨plan,s,rfl,h⟩⟩
  rintro ⟨l,g,eq,ok⟩
  obtain ⟨b,k,b4,wk,h,a⟩ := located s
  obtain ⟨d,i,d4,wi,p,q⟩ := located g
  rw [eq] at p
  obtain ⟨rfl,rfl⟩ := disjoint b4 d4 wk wi h p
  exact (a m).mpr ((q m).mp ok)

theorem positions : Count Location 48 := by
  have y := bySite (firstK 4)
  have num : size (firstK 4)=8 := by simp [size,tally,firstK]
  rw [num] at y
  let F := fun b z => ∃ k, ordinary b (opp b) k ∧ Here b k z
  have c : ∀ b, firstK 4 b → Count (F b) 6 := by
    intro b b4
    have a := bySite (ordinary b (opp b))
    rw [(opposite b4).ordinary6] at a
    exact sumUniform (F:=Here b) (t:=1) a (fun _ _ => singly b4)
      (fun _ _ i j _ h p => (disjoint b4 b4 i j h p).2)
  have d : ∀ i j, firstK 4 i → firstK 4 j → ∀ z, F i z → F j z → i=j := by
    rintro i j i4 j4 z ⟨k,o,h⟩ ⟨r,p,g⟩
    exact (disjoint i4 j4 o p h g).1
  exact (sumUniform (F:=F) y c d).congr (fun _ => board_id.symm)

#print axioms positions

end Optimal
end
end UT3.Kernel
