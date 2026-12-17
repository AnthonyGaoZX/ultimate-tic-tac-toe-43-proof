import UT3.Kernel.Freedom

/-! Count histories at which an optimal strategy for X has a genuine choice. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Optimal
open Prefix Late Shift Three Cross Attack

variable {n t : Nat} {x : Bool} {z : Plain} {u : Board} {past rest plan : List Move}
    {A B D : Player} {m : Move}


variable {b d f g i j k p : Sq} {path : List Sq} {K : Sites} {m₁ m₂ m₃ m₄ : Move}

def ForkAt (b d : Sq) (l : List Move) :=
  ∃ js, Tuples (others 4 b) 7 js ∧
    ∃ k, ordinary b d k ∧ (l=spine js b d 4 d k ∨ l=spine js b d d 4 k)

theorem make (op : Opposite b d) (t : Tuples (others 4 b) 7 path) (wk : ordinary b d k)
    (order : i=4 ∧ j=d ∨ i=d ∧ j=4) : ForkEntry path b d i j k := by
  have nd := (List.reverse_perm _).symm.nodup t.2.1
  have nc : 4∉path := fun h => (t.2.2 _ h).1 rfl
  have fresh : b∉path := fun h => (t.2.2 _ h).2 rfl
  have ctx : Context path.reverse b d :=
    ⟨nd,by simpa using nc,by simpa using t.1,
      ((opposites _ _).mp op).1,((opposites _ _).mp op).2,by simpa using fresh⟩
  have db := op.1
  unfold different at db
  unfold ordinary outer others at wk
  refine ⟨⟨ctx,?_,?_,?_,?_⟩,?_⟩ <;> try unfold rest21 rest19 firstK without
  all_goals grind

theorem toRow : Fork plan ↔ ∃ b, b≠4 ∧ ForkAt b (opp b) plan := by
  rw [fork_id]
  constructor
  · rintro ⟨js,b,d,i,j,k,⟨e,no⟩,rfl⟩
    have t := e.ctx
    have eq : d=opp b := Fin.ext (Nat.add_left_cancel (t.sum.trans (opp_sum b).symm))
    subst d
    have op := ((opposites _ _).mpr ⟨t.b4,t.sum⟩)
    have nc : 4∉js := by simpa using t.nc
    have fresh : b∉js := by simpa using t.fresh
    refine ⟨b,t.b4,js,⟨e.len,(List.reverse_perm js).nodup t.nd,by unfold others;grind⟩,
      k,?_,?_⟩
    · have ok := e.ok
      unfold rest21 rest19 firstK without at ok no
      unfold ordinary outer others;grind
    have ji := e.ji
    have h := op.1
    unfold different at h
    have alt : i=4 ∧ j=opp b ∨ i=opp b ∧ j=4 := by
      unfold rest21 rest19 firstK without at no
      grind
    rcases alt with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
  rintro ⟨b,b4,js,g,k,wk,rfl|rfl⟩
  · exact ⟨_,_,_,_,_,_,make ((opposites _ _).mpr ⟨b4,opp_sum b⟩) g wk (.inl ⟨rfl,rfl⟩),rfl⟩
  exact ⟨_,_,_,_,_,_,make ((opposites _ _).mpr ⟨b4,opp_sum b⟩) g wk (.inr ⟨rfl,rfl⟩),rfl⟩

theorem forkSize (op : Opposite b d) : Count (ForkAt b d) (5040*(6*2)) := by
  have a : Count (Tuples (others 4 b) 7) 5040 := tuples (num_others op.1.1)
  let V := fun (js : List Sq) k l => l=spine js b d 4 d k ∨ l=spine js b d d 4 k
  let F := fun js l => ∃ k, ordinary b d k ∧ V js k l
  have c : ∀ js, Tuples (others 4 b) 7 js → Count (F js) (6*2) := by
    intro js slots
    have y := bySite (ordinary b d)
    rw [op.ordinary6] at y
    apply sumUniform (F:=V js) y
    · intro k _
      have ne := op.1.2.1
      exact (Count.one _).union (Count.one _) (by simp [spine,tail22,ne])
    rintro i j _ _ l (rfl|rfl) (eq|eq) <;> simp [spine,tail22] at eq <;> grind
  apply sumUniform (F:=F) a c
  rintro js qs t u l ⟨i,_,rfl|rfl⟩ ⟨j,_,eq|eq⟩ <;>
    exact (joint (t.1.trans u.1.symm) eq).1

theorem forkCount : Count Fork 483840 := by
  have y := bySite (firstK 4)
  have num : size (firstK 4)=8 := by simp [size,tally,firstK]
  rw [num] at y
  have c : ∀ b, firstK 4 b → Count (ForkAt b (opp b)) (5040*(6*2)) :=
    fun b h => forkSize ((opposites _ _).mpr ⟨h,opp_sum b⟩)
  have w : ∀ i j, firstK 4 i → firstK 4 j → ∀ l, ForkAt i (opp i) l → ForkAt j (opp j) l → i=j := by
    rintro i j _ _ l ⟨js,t,k,_,rfl|rfl⟩ ⟨qs,u,p,_,eq|eq⟩ <;>
      exact (joint (t.1.trans u.1.symm) eq).2
  exact (sumUniform (F:=fun b => ForkAt b (opp b)) y c w).congr (fun _ => toRow.symm)

#print axioms forkCount

end Optimal
end
end UT3.Kernel
