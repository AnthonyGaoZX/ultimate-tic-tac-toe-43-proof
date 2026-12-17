import UT3.Kernel.Independent

/-! A common strategy can leave the initial choice open at every fork. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Optimal
open Prefix Late Shift Three Cross Attack

variable {n t : Nat} {x : Bool} {z : Plain} {u : Board} {past rest plan : List Move}
    {A B D : Player} {m : Move}


variable {b d f g i j k p : Sq} {path : List Sq} {K : Sites} {m₁ m₂ m₃ m₄ : Move}

structure Entry (js : List Sq) (b d i j k : Sq) : Prop where
  ctx : Context js.reverse b d
  ib : i≠b
  jb : j≠b
  ji : j≠i
  ok : rest21 b i j k

def tail22 (b d i j k : Sq) :=
  [(b,i),reply19 b d i,(b,j),reply21 b d i j,(source22 b d (rest21 b i j),k)]

def spine (js : List Sq) (b d i j k : Sq) :=
  (4,4)::(returns js ++ (4,b)::(b,b)::tail22 b d i j k)

theorem Entry.len (e : Entry path b d i j k) : path.length=7 := by
  simpa using e.ctx.len

theorem Entry.length (e : Entry path b d i j k) :
    (spine path b d i j k).length=22 := by
  simp [spine,tail22,returns_len,e.len]

theorem Entry.last (e : Entry path b d i j k) (a : options23 b d (rest21 b i j) k m) :
    Fixed (tail22 b d i j k ++ [m]) 26 false (at17 path.reverse b) := by
  have c := e.ctx
  obtain ⟨v1,law1,ex1⟩ := tenth c.nd c.nc c.len c.b4 c.sum c.fresh
  obtain ⟨v2,p1,_⟩ := ex1 i e.ib
  obtain ⟨v3,law2,ex2⟩ := eleventh c.nd c.nc c.len c.b4 c.sum c.fresh e.ib
  obtain ⟨v4,p2,_⟩ := ex2 j e.jb e.ji
  obtain ⟨v5,law3,ex3⟩ := twelfth c.nd c.nc c.len c.b4 c.sum c.fresh e.ib e.jb e.ji
  obtain ⟨v6,p3,finish⟩ := ex3 k e.ok
  refine ⟨v1,(law1 _ _).mpr ⟨rfl,e.ib⟩,by simp,v2,((p1 _).mpr rfl).1,
    fun _ _ r => (p1 r).mp,v3,(law2 _ _).mpr ⟨rfl,e.jb,e.ji⟩,by simp,
    v4,((p2 _).mpr rfl).1,fun _ _ r => (p2 r).mp,v5,
    (law3 _ _).mpr ⟨rfl,e.ok.1.1,e.ok.1.2,e.ok.2⟩,by simp,
    v6,((p3 m).mpr a).1,by simp,finish m a⟩

theorem openingPair (nd : path.Nodup) (nc : 4∉path) (le : path.length≤7)
    (j4 : j≠4) (fresh : j∉path)
    (t : Fixed rest (40-2*path.length) false
      ((beforeX path j).play true (j,answerAt path j))) :
    Fixed ((4,j)::(j,answerAt path j)::rest) (42-2*path.length) false (centre path) := by
  obtain ⟨a,leg,whereX,ok⟩ := first_nine.2 path nd nc le j j4 fresh
  obtain ⟨u1,u2,_⟩ := times nd nc le j4 fresh
  rw [Fixed,show 42-2*path.length-1=41-2*path.length by omega]
  refine ⟨u1,leg,by simp,?_⟩
  rw [Fixed,show 41-2*path.length-1=40-2*path.length by omega]
  refine ⟨u2,((ok _).mpr rfl).1,?_,t⟩
  rintro _ _ ⟨f,x⟩ valid
  have eq : f=j := whereX _ valid.1
  subst f
  exact Prod.ext rfl ((ok x).mp valid)

theorem climb {js : List Sq} (c : Context (js.reverse++path) b d)
    (t : Fixed rest 26 false (at17 (js.reverse++path) b)) :
    Fixed (returns js ++ (4,b)::(b,b)::rest) (42-2*path.length) false (centre path) := by
  induction js generalizing path with
  | nil =>
    change Context path b d at c
    have a := openingPair (rest:=rest) c.nd c.nc (by simp [c.len]) c.b4 c.fresh
    rw [answerAt,ite_eq_left c.len,show 40-2*path.length=26 by rw [c.len]] at a
    exact a t
  | cons j js ih =>
    have c' : Context (js.reverse++(j::path)) b d := by simpa using c
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp (List.nodup_append.mp c'.nd).2.1
    have nc := c'.nc
    simp only [List.mem_append,List.mem_cons,not_or] at nc
    have len := c'.len
    simp only [List.length_append,List.length_cons] at len
    have a := openingPair (rest:=returns js ++ (4,b)::(b,b)::rest) nd nc.2.2
      (by omega) (Ne.symm nc.2.1) fresh
    rw [answerAt,ite_eq_right (by omega : path.length≠7)] at a
    have h := ih c' (by simpa using t)
    rw [show 42-2*(j::path).length=40-2*path.length by simp only [List.length_cons];omega] at h
    exact a h

theorem Entry.fixed (e : Entry path b d i j k) (a : options23 b d (rest21 b i j) k m) :
    Fixed (spine path b d i j k ++ [m]) 43 true empty := by
  have up := climb (js:=path) (path:=[]) (b:=b) (d:=d) (by simpa using e.ctx)
      (rest:=tail22 b d i j k ++ [m]) (by simpa using e.last a)
  simp only [spine,List.cons_append,List.append_assoc]
  exact ⟨exact43,((first_nine.1 _).mpr rfl).1,fun _ _ r => (first_nine.1 r).mp,up⟩

#print axioms Entry.fixed

end Optimal
end
end UT3.Kernel
