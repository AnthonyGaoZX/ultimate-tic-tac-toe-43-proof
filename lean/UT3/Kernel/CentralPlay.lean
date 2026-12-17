import UT3.Kernel.SevenReply

/-! Identify physical histories up to the earliest horizon change. The exits are in chronological order. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Optimal
open Prefix Late Shift Three Cross

variable {n t : Nat} {x : Bool} {z : Plain} {u : Board} {past rest plan : List Move}
    {A B D : Player} {m : Move}


variable {b d f g i j k p : Sq} {path : List Sq} {K : Sites} {m₁ m₂ m₃ m₄ : Move}

def returns : List Sq → List Move
  | [] => []
  | j::js => (4,j)::(j,4)::returns js

theorem returns_len (q : List Sq) : (returns q).length=2*q.length := by
  induction q with
  | nil => rfl
  | cons j js ih => rw [returns,List.length_cons,List.length_cons,List.length_cons,ih];omega

def Middle (path : List Sq) (ms : List Move) : Prop :=
  ∃ (js : List Sq) (b d : Sq) (tail : List Move),
    Context (js.reverse ++ path) b d ∧ Last7 b d tail ∧
      ms = returns js ++ (4,b)::(b,b)::tail

theorem centerPair (nd : path.Nodup) (nc : 4∉path) (le : path.length≤7) :
    Stays ((f,j)::m::rest) (42-2*path.length) false (centre path) ↔
      f=4 ∧ (j≠4 ∧ j∉path) ∧ m=(j,answerAt path j) ∧
        Stays rest (40-2*path.length) false ((beforeX path j).play true m) := by
  let Y := fun i : Sq => i≠4 ∧ i∉path
  let G := fun (i : Sq) (p : Move) => p=(i,answerAt path i)
  obtain ⟨_,count⟩ := path_standard nd nc
  obtain ⟨q,hq,out⟩ := pick (S:=fun q => ¬used path q ∧ q≠4)
    (by
      have co := complement (used path)
      have de := drop_le (fun q => ¬used path q) 4
      omega)
  have law : ∀ a i, (a,i)∈(centre path).moves ↔ a=4 ∧ Y i := by
    intro a i
    refine ⟨(Prefix.routes nd nc out hq).1 _,?_⟩
    rintro ⟨rfl,ne,ok⟩
    exact (Prefix.routes nd nc ne ok).2.1
  have t := (times nd nc le out hq).1
  rw [show 42-2*path.length=40-2*path.length+2 by omega] at t ⊢
  apply splitPair (G:=G) t law
  intro i ni
  refine ⟨?_,?_⟩
  · rw [show 40-2*path.length+1=41-2*path.length by omega]
    exact (times nd nc le ni.1 ni.2).2.1
  rintro ⟨a,k⟩
  constructor
  · intro r
    have eq : a=i := (Prefix.routes nd nc ni.1 ni.2).2.2 _ r.1
    subst a
    exact Prod.ext rfl ((allResponses nd nc le ni.1 ni.2 k).mp r)
  intro e
  rw [show (a,k)=(i,answerAt path i) from e]
  exact (allResponses nd nc le ni.1 ni.2 _).mpr rfl

theorem decode (nd : path.Nodup) (nc : 4∉path) (num : path.length+t=7)
    (len : rest.length=23-2*path.length)
    (s : Stays rest (42-2*path.length) false (centre path)) : Middle path rest := by
  induction t generalizing path rest with
  | zero =>
    rcases rest with _|⟨⟨f,j⟩,_|⟨a,tail⟩⟩ <;> simp only [List.length_cons,List.length_nil] at len <;>
      try omega
    have seven : path.length=7 := by omega
    obtain ⟨rfl,⟨j4,fresh⟩,rfl,left⟩ := (centerPair nd nc (by omega)).mp s
    rw [answerAt,ite_eq_left seven] at *
    let e : Sq := ⟨8-j.val,by omega⟩
    have c : Context path j e := ⟨nd,nc,seven,j4,show j.val+(8-j.val)=8 by omega,fresh⟩
    refine ⟨[],j,e,tail,c,?_,rfl⟩
    rw [show 40-2*path.length=26 by omega] at left
    exact (last7 c (by omega)).mp left
  | succ t ih =>
    rcases rest with _|⟨⟨f,j⟩,_|⟨a,tail⟩⟩ <;> simp only [List.length_cons,List.length_nil] at len <;>
      try omega
    obtain ⟨rfl,⟨j4,fresh⟩,rfl,left⟩ := (centerPair nd nc (by omega)).mp s
    rw [answerAt,ite_eq_right (by omega : path.length≠7)] at *
    have nd' := List.nodup_cons.mpr ⟨fresh,nd⟩
    have nc' : 4∉j::path := by simp [nc,Ne.symm j4]
    have ln : (j::path).length=path.length+1 := rfl
    rw [show 40-2*path.length=42-2*(j::path).length by omega] at left
    obtain ⟨js,b,d,tail',c,ls,eq⟩ := ih nd' nc' (by omega) (rest:=tail) (by omega) left
    exact ⟨j::js,b,d,tail',by simpa using c,ls,by simp [returns,eq]⟩


theorem encode {js : List Sq} (c : Context (js.reverse++path) b d) (z : Last7 b d rest) :
    Stays (returns js ++ (4,b)::(b,b)::rest) (42-2*path.length) false (centre path) := by
  induction js generalizing path with
  | nil =>
    change Context path b d at c
    change Stays ((4,b)::(b,b)::rest) _ _ _
    apply (centerPair c.nd c.nc (by simp [c.len])).mpr
    rw [answerAt,ite_eq_left c.len,show 40-2*path.length=26 by rw [c.len]]
    exact ⟨rfl,⟨c.b4,c.fresh⟩,rfl,(last7 c z.len).mpr z⟩
  | cons j js ih =>
    have c' : Context (js.reverse++(j::path)) b d := by simpa using c
    have nd := List.nodup_append.mp c'.nd |>.2.1
    obtain ⟨fresh,nd'⟩ := List.nodup_cons.mp nd
    have nc := c'.nc
    simp only [List.mem_append,List.mem_cons,not_or] at nc
    have len := c'.len
    simp only [List.length_append,List.length_cons] at len
    rw [returns,List.cons_append,List.cons_append]
    apply (centerPair nd' nc.2.2 (by omega)).mpr
    rw [answerAt,ite_eq_right (by omega : path.length≠7)]
    refine ⟨rfl,⟨Ne.symm nc.2.1,fresh⟩,rfl,?_⟩
    have a := ih c'
    rw [show 42-2*(j::path).length=40-2*path.length by simp only [List.length_cons];omega] at a
    exact a

def Book24 (ms : List Move) : Prop :=
  ∃ (js : List Sq) (b d : Sq) (tail : List Move),
    js.Nodup ∧ 4∉js ∧ js.length=7 ∧ b≠4 ∧ b.val+d.val=8 ∧ b∉js ∧ Last7 b d tail ∧
      ms = (4,4)::(returns js ++ (4,b)::(b,b)::tail)

theorem book24 :
    rest.length=24 ∧ Achievable rest ↔ Book24 rest := by
  constructor
  · rintro ⟨len,play⟩
    have s := (optimal_path (by omega : rest.length<43)).mp play
    rcases rest with _|⟨m,ms⟩
    · contradiction
    rw [List.length_cons] at len
    have hit := (first_nine.1 m).mp ⟨s.2.1,s.2.2.exact.1⟩
    subst m
    obtain ⟨js,b,d,tail,c,z,eq⟩ :=
      decode (path:=[]) (rest:=ms) (by simp) (by simp) (t:=7) rfl (by simp;omega) s.2.2
    exact ⟨js,b,d,tail,by simpa [(List.reverse_perm js).nodup_iff] using c.nd,by simpa using c.nc,by simpa using c.len,
      c.b4,c.sum,by simpa using c.fresh,z,by rw [eq]⟩
  rintro ⟨js,b,d,tail,nd,nc,len,b4,sum,fresh,z,rfl⟩
  have c : Context (js.reverse++[]) b d :=
    ⟨by simpa [(List.reverse_perm js).nodup_iff] using nd,by simpa using nc,by simpa using len,b4,sum,by simpa using fresh⟩
  have n : ((4,4)::(returns js ++ (4,b)::(b,b)::tail)).length=24 := by
    simp [returns_len,len,z.len]
  refine ⟨n,(optimal_path (by rw [n];decide)).mpr ?_⟩
  exact ⟨exact43,((first_nine.1 _).mpr rfl).1,encode c z⟩

#print axioms book24


end Optimal
end
end UT3.Kernel
