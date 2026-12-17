import UT3.Kernel.CountEnd

/-! Sum over ordered exits i, j and k. Keep both optimal moves when there are two. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Optimal
open Prefix Late Shift Three Cross Attack

variable {n t : Nat} {x : Bool} {z : Plain} {u : Board} {past rest plan : List Move}
    {A B D : Player} {m : Move}


variable {b d f g i j k p : Sq} {path : List Sq} {K : Sites} {m₁ m₂ m₃ m₄ : Move}

def c3 (b d : Sq) (K : Sites) := sumOver K (amount b d K)
def c5 (b d i : Sq) := sumOver (rest19 b i) (fun j => c3 b d (rest21 b i j))
def c7 (b d : Sq) := sumOver (firstK b) (c5 b d)

def P3 (b d : Sq) (K : Sites) (l : List Move) : Prop :=
  ∃ o m r, Last3 b d K o m r ∧ l=[o,m,r]

def P5 (b d i : Sq) (l : List Move) : Prop :=
  ∃ o m r s t, Last5 b d i o m r s t ∧ l=[o,m,r,s,t]

theorem total3 (op : Opposite b d) (six : size K=6)
    (sub : ∀ x, K x → x≠b) : Count (P3 b d K) (c3 b d K) := by
  let F := fun k l => ∃ r, lastBy b d K k r ∧ (source22 b d K,k)::r=l
  have c : ∀ k, K k → Count (F k) (amount b d K k) :=
    fun k ok => (totalBy op six ok sub).cons _
  have dis : ∀ i j, K i → K j → ∀ x, F i x → F j x → i=j := by
    rintro i j _ _ x ⟨r,_,rfl⟩ ⟨s,_,eq⟩
    exact (congrArg Prod.snd (List.cons.inj eq).1).symm
  apply (sum9 _ _ _ c dis).congr
  intro l
  constructor
  · rintro ⟨k,ok,_,⟨m,el,_,r,eq⟩,rfl⟩
    subst_vars
    exact ⟨_,_,_,⟨rfl,ok,el,r⟩,rfl⟩
  rintro ⟨⟨a,k⟩,m,r,⟨eq,ok,el,y⟩,rfl⟩
  dsimp only at eq;subst a
  exact ⟨k,ok,[m,r],⟨m,el,r,y,rfl⟩,rfl⟩

theorem total5 (op : Opposite b d) (ib : i≠b) : Count (P5 b d i) (c5 b d i) := by
  let F := fun j l => ∃ r, P3 b d (rest21 b i j) r ∧ [(b,j),reply21 b d i j]++r=l
  have c : ∀ j, rest19 b i j → Count (F j) (c3 b d (rest21 b i j)) := by
    intro j ok
    have a : size (rest19 b i)+1=8 :=
      (drop_eq (S:=firstK b) (p:=i) ib).trans (firstSize b (Ne.symm op.1.1))
    have t : size (rest21 b i j)+1=size (rest19 b i) := drop_eq ok
    exact (total3 op (K:=rest21 b i j) (by omega) (fun _ h => h.1.1)).before _
  have dis : ∀ j k, rest19 b i j → rest19 b i k → ∀ x, F j x → F k x → j=k := by
    rintro j k _ _ x ⟨r,_,rfl⟩ ⟨s,_,eq⟩
    simp at eq;exact eq.1.symm
  apply (sum9 _ _ _ c dis).congr
  intro l
  constructor
  · rintro ⟨j,ok,_,⟨r,s,t,y,rfl⟩,rfl⟩
    exact ⟨(b,j),reply21 b d i j,r,s,t,⟨rfl,ok,rfl,y⟩,rfl⟩
  rintro ⟨⟨a,j⟩,m,r,s,t,⟨eq,ok,e,y⟩,rfl⟩
  dsimp only at eq e;subst a m
  exact ⟨j,ok,[r,s,t],⟨r,s,t,y,rfl⟩,rfl⟩

theorem total7 (op : Opposite b d) : Count (Last7 b d) (c7 b d) := by
  let F := fun i l => ∃ r, P5 b d i r ∧ [(b,i),reply19 b d i]++r=l
  have c : ∀ i, firstK b i → Count (F i) (c5 b d i) :=
    fun i ib => (total5 op ib).before _
  have dis : ∀ i j, firstK b i → firstK b j → ∀ x, F i x → F j x → i=j := by
    rintro i j _ _ x ⟨r,_,rfl⟩ ⟨s,_,eq⟩
    simp at eq;exact eq.1.symm
  apply (sum9 _ _ _ c dis).congr
  intro l
  constructor
  · rintro ⟨i,ib,_,⟨o,m,r,s,t,h,rfl⟩,rfl⟩
    exact ⟨rfl,ib,rfl,h⟩
  intro h
  unfold Last7 at h
  split at h
  · rename_i a x o y r s t
    obtain ⟨eq,ib,rfl,g⟩ := h
    refine ⟨a.2,ib,[o,y,r,s,t],⟨o,y,r,s,t,g,rfl⟩,?_⟩
    simp [← eq]
  contradiction

#print axioms total7

end Optimal
end
end UT3.Kernel
