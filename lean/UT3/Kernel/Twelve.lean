import UT3.Kernel.FiveOpen

/-! The first choice. Both special exits gone by ply 20 give exactly two equally good replies to every ply 22. Otherwise there is exactly one. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Three
open Guard Late

variable {a b c d f g h i j k p q r t x y z : Sq} {m n l : Nat} {Z U W S T R V L : Sites}
    {v : Profile} {e w : Grid} {B : Goal} {u : Board} {z' : Tile} {o : Option Sq} {turn : Bool}


open Prefix Shift Attack

variable {path : List Sq} {K : Sites}

theorem routes (t : Duel u b d U R) (many : 0<size R) (i j : Sq) :
    (i,j) ∈ u.moves ↔ i=d ∧ R j := by
  obtain ⟨k,rk⟩ := pick many
  have active : u.active=some d := by
    have slot : grid u d k := by rw [t.slots];exact .inr (.inl ⟨rfl,rk⟩)
    exact t.act.trans (aim_open slot)
  have diff := t.op.1.2.2
  have nd : ¬ordinary b d d := by simp [ordinary,outer]
  have nr : ¬R d := fun x => nd (t.right _ x)
  have nu : ¬U d := fun x => nd (t.left _ x)
  rw [move_iff,active,allows_some,t.slots]
  unfold fans;grind

theorem dual21 (op : Opposite b d) (done4 : ¬rest21 b i j 4) (doneD : ¬rest21 b i j d)
    (ji : j≠i) :
    pair 4 d i ∧ pair 4 d j ∧ rest21 b i j=ordinary b d ∧
    after21 path b d i j=stage21 path b d i j := by
  have bd := op.1.2.2
  have fb := op.1.1
  have fd := op.1.2.1
  have cases : i=4 ∧ j=d ∨ i=d ∧ j=4 := by
    unfold rest21 rest19 without firstK at *
    grind
  rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    refine ⟨by unfold pair;grind,by unfold pair;grind,?_,?_⟩
  · funext;unfold rest21 rest19 firstK ordinary outer others without;grind
  · simp [after21,stage21,after19,reply19,reply21,pairPlay,Ne.symm fd]
  · funext;unfold rest21 rest19 firstK ordinary outer others without;grind
  · simp [after21,stage21,after19,reply19,reply21,pairPlay,Ne.symm fd]

def source22 (b d : Sq) (K : Sites) := if K 4 ∨ K d then b else d

def options23 (b d : Sq) (K : Sites) (k : Sq) (m : Move) : Prop :=
  if K 4 ∨ K d then m=rule b d K k else m=(k,b) ∨ m=(k,d)

theorem twelfth (nd : path.Nodup) (nc : 4∉path) (len : path.length=7)
    (b4 : b≠4) (sum : b.val+d.val=8) (fresh : b∉path) (ib : i≠b) (jb : j≠b) (ji : j≠i) :
    let u := after21 path b d i j
    let K := rest21 b i j
    ExactLeft 22 false u ∧
    (∀ f k, (f,k)∈u.moves ↔ f=source22 b d K ∧ k≠b ∧ k≠i ∧ k≠j) ∧
    ∀ k, K k →
      let w := u.play false (source22 b d K,k)
      ExactLeft 21 true w ∧ (∀ m, Best w 20 m ↔ options23 b d K k m) ∧
      (∀ m, options23 b d K k m → ExactLeft 20 false (w.play true m)) := by
  have op := (opposites _ _).mpr ⟨b4,sum⟩
  obtain ⟨_,_,here,six,out⟩ := (eleventh nd nc len b4 sum fresh ib).2.2 j jb ji
  let K := rest21 b i j
  change size K=6 at six
  refine ⟨here,?_,?_⟩
  · intro f k
    by_cases yes : K 4 ∨ K d
    · rw [(out.1 yes).moves]
      simp only [source22,show rest21 b i j 4 ∨ rest21 b i j d from yes,ite_true]
      unfold rest21 rest19 firstK without;grind
    have no : ¬K 4 ∧ ¬K d := by grind
    obtain ⟨_,_,eq,_⟩ := dual21 (path:=path) op no.1 no.2 ji
    rw [routes (out.2 no) (by rw [← eq];exact Nat.lt_of_lt_of_eq (by decide : 0<6) six.symm)]
    have nn : ¬(rest21 b i j 4 ∨ rest21 b i j d) := yes
    simp only [source22,nn,ite_false,← eq]
    unfold rest21 rest19 firstK without;grind
  intro k ok
  by_cases yes : K 4 ∨ K d
  · have s := out.1 yes
    have r := (s.play (by exact Nat.le_of_eq six.symm) ok (fun _ => s.freeLast six)).1
    rw [show size (rest21 b i j)=6 from six] at r
    have yy : rest21 b i j 4 ∨ rest21 b i j d := yes
    simp only [source22,options23,yy,ite_true]
    exact ⟨r.1,r.2.1,fun _ h => h.symm ▸ r.2.2⟩
  have no : ¬K 4 ∧ ¬K d := by grind
  obtain ⟨fi,sj,eq,e⟩ := dual21 (path:=path) op no.1 no.2 ji
  have wk : ordinary b d k := by rw [← eq];exact ok
  obtain ⟨_,_,a,f,x⟩ := bothExact nd nc len op fresh fi sj ji wk
  have nn : ¬(rest21 b i j 4 ∨ rest21 b i j d) := yes
  simp only [source22,options23,nn,ite_false,e]
  exact ⟨a,f,fun m hm => hm.elim (fun eq => eq.symm ▸ x b (.inl rfl))
    (fun eq => eq.symm ▸ x d (.inr rfl))⟩

#print axioms twelfth

end Three
end
end UT3.Kernel
