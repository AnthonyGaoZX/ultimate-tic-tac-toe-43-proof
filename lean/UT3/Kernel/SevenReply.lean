import UT3.Kernel.Guide

/-! The last seven plies of an optimal length-24 history, in physical coordinates. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Optimal
open Prefix Late Shift Three Cross

variable {n t : Nat} {x : Bool} {z : Plain} {u : Board} {past rest plan : List Move}
    {A B D : Player} {m : Move}


variable {b d f g i j k p : Sq} {path : List Sq} {K : Sites} {m₁ m₂ m₃ m₄ : Move}

theorem splitPair {a : Sq} {Y : Sq → Prop} {G : Sq → Move → Prop}
    (t : ExactLeft (n+2) false u)
    (next : ∀ f i, (f,i)∈u.moves ↔ f=a ∧ Y i)
    (reply : ∀ i, Y i →
      let w := u.play false (a,i)
      ExactLeft (n+1) true w ∧ (∀ m, Best w n m ↔ G i m)) :
    Stays ((f,i)::m::rest) (n+2) false u ↔
      f=a ∧ Y i ∧ G i m ∧ Stays rest n false ((u.play false (a,i)).play true m) := by
  constructor
  · intro run
    have ⟨fa,yi⟩ := (next f i).mp run.2.1
    subst f
    have go := run.2.2
    have left : Stays rest n false ((u.play false (a,i)).play true m) := go.2.2
    exact ⟨rfl,yi,((reply i yi).2 m).mp ⟨go.2.1,left.exact.1⟩,left⟩
  rintro ⟨rfl,yi,ok,left⟩
  have r := reply i yi
  exact ⟨t,(next _ _).mpr ⟨rfl,yi⟩,r.1,((r.2 m).mpr ok).1,left⟩

def Final (b d : Sq) (K : Sites) (k : Sq) (m o : Move) : Prop :=
  o.1=src24 b d K k m ∧ dest24 b d K k m o.2 ∧ ¬fast24 b d (without K k) o.2

theorem last24 (now : ExactLeft 20 false u)
    (s : Receipt u b d (without K k) (src24 b d K k m) (dest24 b d K k m)) :
    Stays [m₄] 20 false u ↔ Final b d K k m m₄ := by
  rcases m₄ with ⟨a,p⟩
  constructor
  · intro run
    obtain ⟨eq,dp⟩ := (s.1 a p).mp run.2.1
    subst a
    refine ⟨rfl,dp,?_⟩
    intro bad
    have r := s.2 p dp
    rw [horizon24,ite_eq_left bad] at r
    exact run.2.2.exact.2 13 (by decide) r.1
  rintro ⟨eq,dp,avoid⟩
  dsimp only at eq dp avoid
  subst a
  have r := s.2 p dp
  rw [horizon24,ite_eq_right avoid] at r
  exact ⟨now,(s.1 _ _).mpr ⟨rfl,dp⟩,r⟩

structure Context (path : List Sq) (b d : Sq) : Prop where
  nd : path.Nodup
  nc : 4∉path
  len : path.length=7
  b4 : b≠4
  sum : b.val+d.val=8
  fresh : b∉path

def Last3 (b d : Sq) (K : Sites) (o m r : Move) : Prop :=
  o.1=source22 b d K ∧ K o.2 ∧ options23 b d K o.2 m ∧ Final b d K o.2 m r

theorem last3 (c : Context path b d) (ib : i≠b) (jb : j≠b) (ji : j≠i) :
    Stays [m₂,m₃,m₄] 22 false (after21 path b d i j) ↔
    Last3 b d (rest21 b i j) m₂ m₃ m₄ := by
  rcases m₂ with ⟨f,k⟩
  obtain ⟨val,legal,moves⟩ := twelfth c.nd c.nc c.len c.b4 c.sum c.fresh ib jb ji
  let K := rest21 b i j
  have step : ∀ a l, (a,l)∈(after21 path b d i j).moves ↔ a=source22 b d K ∧ K l := by
    intro a l
    rw [legal];unfold K rest21 rest19 firstK without;grind
  rw [splitPair (n:=20) (G:=options23 b d K) val step (fun l y =>
    ⟨(moves l y).1,(moves l y).2.1⟩)]
  apply and_congr_right;intro _
  apply and_congr_right;intro ok
  apply and_congr_right;intro eligible
  have t := twentyFourth c.nd c.nc c.len c.b4 c.sum c.fresh ib jb ji ok eligible
  exact last24 t.1 t.2


def Last5 (b d i : Sq) (o m r s t : Move) : Prop :=
  o.1=b ∧ (o.2≠b ∧ o.2≠i) ∧ m=reply21 b d i o.2 ∧ Last3 b d (rest21 b i o.2) r s t

theorem last5 (c : Context path b d) (ib : i≠b) :
    Stays [m,m₁,m₂,m₃,m₄] 24 false (after19 path b d i) ↔
    Last5 b d i m m₁ m₂ m₃ m₄ := by
  rcases m with ⟨f,j⟩
  obtain ⟨val,legal,moves⟩ := eleventh c.nd c.nc c.len c.b4 c.sum c.fresh ib
  rw [splitPair (n:=22) (G:=fun j r => r=reply21 b d i j) (Y:=fun j => j≠b ∧ j≠i)
    val legal (fun j y => ⟨(moves j y.1 y.2).1,(moves j y.1 y.2).2.1⟩)]
  apply and_congr_right;intro _
  apply and_congr_right;intro ok
  apply and_congr_right;intro eligible
  subst m₁
  exact last3 c ib ok.1 ok.2

def Last7 (b d : Sq) : List Move → Prop
  | [a,x,o,y,r,s,t] => a.1=b ∧ a.2≠b ∧ x=reply19 b d a.2 ∧ Last5 b d a.2 o y r s t
  | _ => False

theorem Last7.len (s : Last7 b d rest) : rest.length=7 := by
  unfold Last7 at s
  split at s <;> simp_all

theorem last7 (c : Context path b d) (len : rest.length=7) :
    Stays rest 26 false (at17 path b) ↔ Last7 b d rest := by
  rcases rest with _|⟨⟨f,i⟩,_|⟨x,_|⟨o,_|⟨y,_|⟨r,_|⟨s,_|⟨t,_|⟨w,l⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.length_cons,List.length_nil] at len <;> try omega
  obtain ⟨val,legal,moves⟩ := tenth c.nd c.nc c.len c.b4 c.sum c.fresh
  rw [splitPair (n:=24) (G:=fun i r => r=reply19 b d i) (Y:=fun i => i≠b)
    val legal (fun i y => ⟨(moves i y).1,(moves i y).2.1⟩)]
  rw [Last7]
  apply and_congr_right;intro _
  apply and_congr_right;intro ib
  apply and_congr_right;intro eligible
  subst x
  exact last5 c ib

#print axioms last7


end Optimal
end
end UT3.Kernel
