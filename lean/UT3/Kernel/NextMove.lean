import UT3.Kernel.Spine

/-! Every globally optimal path of length 23 has an optimal extension. Its prefix determines the parameters without a symmetry assumption. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Optimal
open Prefix Late Shift Three Cross Attack

variable {n t : Nat} {x : Bool} {z : Plain} {u : Board} {past rest plan : List Move}
    {A B D : Player} {m : Move}


variable {b d f g i j k p : Sq} {path : List Sq} {K : Sites} {m₁ m₂ m₃ m₄ : Move}

theorem choose (t : ExactLeft (n+2) x u) :
    ∃ m ∈ u.moves, ExactLeft (n+1) (!x) (u.play x m) := by
  have high := t.1
  have low := t.2 (n+1) (by omega)
  rw [Force] at high low
  rcases high with won|⟨ho,hm,go⟩
  · exact (low (.inl won)).elim
  cases x
  · have pick : ∃ m ∈ u.moves, ¬Force n true (u.play false m) := by
      apply Classical.byContradiction
      intro bad
      apply low
      refine .inr ⟨ho,hm,?_⟩
      intro m mem
      exact Classical.byContradiction (fun nh => bad ⟨m,mem,nh⟩)
    obtain ⟨m,leg,no⟩ := pick
    exact ⟨m,leg,go m leg,fun k lt w => no (w.weaken (by omega))⟩
  simp only [ite_true] at go
  obtain ⟨m,leg,w⟩ := go
  refine ⟨m,leg,w,?_⟩
  intro k lt early
  exact low (.inr ⟨ho,hm,m,leg,early.weaken (by omega)⟩)

theorem Stays.longer (num : rest.length+2≤n) (s : Stays rest n x u) :
    ∃ m, Stays (rest++[m]) n x u := by
  induction rest generalizing n x u with
  | nil =>
    obtain ⟨k,rfl⟩ : ∃ k, n=k+2 := ⟨n-2,by omega⟩
    obtain ⟨m,leg,t⟩ := choose s.exact
    exact ⟨m,s.exact,leg,t⟩
  | cons m ms ih =>
    rw [List.length_cons] at num
    obtain ⟨r,t⟩ := ih (n:=n-1) (by omega) s.2.2
    exact ⟨r,s.1,s.2.1,t⟩

theorem extend23 (len : plan.length=23) (a : Achievable plan) :
    ∃ m, Book24 (plan++[m]) := by
  have h := (optimal_path (show plan.length<43 by omega)).mp a
  obtain ⟨m,t⟩ := h.longer (by omega)
  have k : (plan++[m]).length=24 := by simp [len]
  exact ⟨m,book24.mp ⟨k,(optimal_path (by omega)).mpr t⟩⟩

theorem identify {s t a h x : Sq} {js : List Sq}
    (c : Entry path b d i j k) (c' : Entry js s t a h x)
    (eq : spine path b d i j k=spine js s t a h x) :
    path=js ∧ b=s ∧ d=t ∧ i=a ∧ j=h ∧ k=x := by
  have z := joint (c.len.trans c'.len.symm) eq
  obtain ⟨rfl,rfl⟩ := z
  have dt : d=t := Fin.ext (Nat.add_left_cancel (c.ctx.sum.trans c'.ctx.sum.symm))
  simp [spine,tail22] at eq
  exact ⟨rfl,rfl,dt,eq.1,eq.2.2.1,eq.2.2.2.2.2⟩

theorem removeLast {l r : List Move} {x y : Move} (eq : l++[x]=r++[y]) :
    l=r ∧ x=y := by
  have t := congrArg List.reverse eq
  simp at t
  exact t.symm

theorem projected (a : Book24 (plan++[m])) :
    ∃ js b d i j k, Entry js b d i j k ∧ ∃ m₁,
      plan=spine js b d i j k ++ [m₁] ∧ options23 b d (rest21 b i j) k m₁ := by
  obtain ⟨js,b,d,tail,nd,nc,len,b4,sum,fresh,s,p⟩ := a
  have c : Context js.reverse b d :=
    ⟨(List.reverse_perm _).symm.nodup nd,by simpa using nc,by simpa using len,b4,sum,by simpa using fresh⟩
  unfold Last7 at s
  split at s
  · rename_i o x o' y v r w
    rcases o with ⟨f,i⟩
    rcases o' with ⟨g,j⟩
    rcases v with ⟨l,k⟩
    obtain ⟨eq,ib,rfl,h⟩ := s
    obtain ⟨e,⟨jb,ji⟩,rfl,v⟩ := h
    obtain ⟨e',ok,choice,_⟩ := v
    dsimp only at eq e e' choice ok
    subst f g l
    have q : plan++[m]=(spine js b d i j k++[r])++[w] := by
      simpa [spine,tail22] using p
    exact ⟨js,b,d,i,j,k,⟨c,ib,jb,ji,ok⟩,r,(removeLast q).1,choice⟩
  contradiction

#print axioms projected


theorem valid23 (len : plan.length=22) (a : Achievable (plan++[m])) :
    ∃ js b d i j k, Entry js b d i j k ∧
      plan=spine js b d i j k ∧ options23 b d (rest21 b i j) k m := by
  obtain ⟨p,y⟩ := extend23 (by simp [len]) a
  obtain ⟨js,b,d,i,j,k,c,r,eq,el⟩ := projected y
  obtain ⟨hit,rfl⟩ := removeLast eq
  exact ⟨js,b,d,i,j,k,c,hit,el⟩

theorem Entry.options (c : Entry path b d i j k) :
    Achievable (spine path b d i j k++[m]) ↔ options23 b d (rest21 b i j) k m := by
  constructor
  · intro h
    obtain ⟨js,s,t,a,v,l,c',eq,y⟩ := valid23 c.length h
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := identify c c' eq
    exact y
  intro y
  have ok := follow (fun _ => m) (by simp [c.length])
    (fun _ _ z => (removeLast z).2) (c.fixed y)
  obtain ⟨B,lo,track⟩ := ok
  exact ⟨_,B,Pick.optimal _,lo,track⟩

def Fork (l : List Move) : Prop :=
  l.length=22 ∧ ∃ r s, r≠s ∧ Achievable (l++[r]) ∧ Achievable (l++[s])

def ForkEntry (js : List Sq) (b d i j k : Sq) : Prop :=
  Entry js b d i j k ∧ ¬(rest21 b i j 4 ∨ rest21 b i j d)

theorem fork_id : Fork plan ↔
    ∃ js b d i j k, ForkEntry js b d i j k ∧ plan=spine js b d i j k := by
  constructor
  · rintro ⟨len,r,s,diff,ar,as'⟩
    obtain ⟨js,b,d,i,j,k,c,rfl,h⟩ := valid23 len ar
    have hs := c.options.mp as'
    refine ⟨js,b,d,i,j,k,⟨c,?_⟩,rfl⟩
    intro yes
    simp only [options23,yes,ite_true] at h hs
    exact diff (h.trans hs.symm)
  rintro ⟨js,b,d,i,j,k,⟨c,no⟩,rfl⟩
  have bd := ((opposites _ _).mpr ⟨c.ctx.b4,c.ctx.sum⟩).1.2.2
  refine ⟨c.length,(k,b),(k,d),by simp [bd],c.options.mpr ?_,c.options.mpr ?_⟩ <;>
    simp [options23,no]

#print axioms fork_id


end Optimal
end
end UT3.Kernel
