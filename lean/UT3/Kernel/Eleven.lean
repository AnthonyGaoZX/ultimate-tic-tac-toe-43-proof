import UT3.Kernel.Frame

/-! All seven choices at ply twenty. They lead to a unique optimal eleventh move for X. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Three
open Guard Late

variable {a b c d f g h i j k p q r t x y z : Sq} {m n l : Nat} {Z U W S T R V L : Sites}
    {v : Profile} {e w : Grid} {B : Goal} {u : Board} {z' : Tile} {o : Option Sq} {turn : Bool}


open Prefix Shift Attack
variable {K : Sites} {path : List Sq}

theorem firstSize (b : Sq) (b4 : b≠4) : size (firstK b)=8 := by
  have drop : size (without (firstK b) 4)+1=size (firstK b) := drop_eq (Ne.symm b4)
  have eq : without (firstK b) 4=others 4 b := by funext;unfold firstK without others;grind
  rw [eq,num_others (Ne.symm b4)] at drop
  exact drop.symm

def after19 (path : List Sq) (b d i : Sq) :=
  ((at17 path b).play false (b,i)).play true (reply19 b d i)

def rest19 (b i : Sq) := without (firstK b) i

def reply21 (b d i j : Sq) : Move :=
  if j=4 then (if i=d then (d,d) else (d,b))
  else if j=d ∧ i=4 then (d,d) else (j,b)

def after21 (path : List Sq) (b d i j : Sq) :=
  ((after19 path b d i).play false (b,j)).play true (reply21 b d i j)

def rest21 (b i j : Sq) := without (rest19 b i) j

theorem introduced (nd : path.Nodup) (nc : 4∉path) (len : path.length=7)
    (op : Opposite b d) (fresh : b∉path) (ib : i≠b) :
    size (rest19 b i)=7 ∧ Frame (after19 path b d i) b d (rest19 b i) := by
  have b4 := Ne.symm op.1.1
  have s := Frame.begin nd nc len op fresh
  have n := firstSize b b4
  have start : FreeOK (at17 path b) b d (firstK b) := by
    intro _
    have f := (openFirst nd nc len op fresh).2.1
    have db := Ne.symm op.1.2.2
    simpa [n,rule,show firstK b d from db] using f
  have eq : rule b d (firstK b) i = reply19 b d i := by
    have bd := op.1.2.2
    have fb := op.1.1
    unfold rule firstK reply19;grind
  have r := (s.play (by omega) (k:=i) ib (fun _ => start)).2.1
  have remains : rest19 b i 4 ∨ rest19 b i d := by
    have fb := op.1.1
    have bd := op.1.2.2
    have fd := op.1.2.1
    unfold rest19 without firstK;grind
  have drop : size (rest19 b i)+1=8 := (drop_eq (S:=firstK b) (p:=i) ib).trans n
  rw [nextBoard,eq] at r
  exact ⟨by omega,r remains⟩

theorem laterOK (s : Frame u b d (rest19 b i)) (ib : i≠b) :
    FreeOK u b d (rest19 b i) := by
  intro ff
  have oi : others 4 b i := ⟨Ne.symm ff.2,ib⟩
  have tx := s.unopened ff
  have eq : without (rest19 b i) 4=without (others 4 b) i := by
    funext;unfold rest19 firstK others without;grind
  rw [eq] at tx
  have drop : size (rest19 b i)+1=8 :=
    (drop_eq (S:=firstK b) (p:=i) ib).trans (firstSize b (Ne.symm s.op.1.1))
  have val : rule b d (rest19 b i) 4=nextFree b d i := by
    have bd := s.op.1.2.2
    unfold rule nextFree rest19 firstK without;grind
  rw [val,show 2*(4+size (rest19 b i))=22 by omega]
  exact later tx.1 tx.2 s.op oi

theorem eleventh (nd : path.Nodup) (nc : 4∉path) (len : path.length=7)
    (b4 : b≠4) (sum : b.val+d.val=8) (fresh : b∉path) (ib : i≠b) :
    let u := after19 path b d i
    ExactLeft 24 false u ∧
    (∀ f j, (f,j)∈u.moves ↔ f=b ∧ j≠b ∧ j≠i) ∧
    ∀ j, j≠b → j≠i →
      let w := u.play false (b,j)
      ExactLeft 23 true w ∧ (∀ m, Best w 22 m ↔ m=reply21 b d i j) ∧
      ExactLeft 22 false (w.play true (reply21 b d i j)) ∧
      size (rest21 b i j)=6 ∧ Out (after21 path b d i j) b d (rest21 b i j) := by
  have op := (opposites _ _).mpr ⟨b4,sum⟩
  obtain ⟨seven,s⟩ := introduced nd nc len op fresh ib
  have t := s.left
  rw [seven] at t
  refine ⟨t,s.moves,?_⟩
  intro j jb ji
  have ok : rest19 b i j := ⟨jb,ji⟩
  have drop : size (rest21 b i j)+1=7 := (drop_eq ok).trans seven
  have eq : rule b d (rest19 b i) j = reply21 b d i j := by
    have bd := op.1.2.2
    have fb := op.1.1
    unfold rule reply21 rest19 firstK without;grind
  obtain ⟨r,g⟩ := s.play (by omega) ok (fun _ => laterOK s ib)
  rw [eq,seven] at r
  rw [nextBoard,eq] at g
  exact ⟨r.1,r.2.1,r.2.2,by omega,g⟩

#print axioms eleventh

end Three
end
end UT3.Kernel
