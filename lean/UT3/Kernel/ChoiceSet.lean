import UT3.Kernel.Restore

/-! A four-element set S for each possible initial loop, optionally including one earlier ordinary field. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Three
open Guard Late

variable {a b c d f g h i j k p q r t x y z : Sq} {m n l : Nat} {Z U W S T R V L : Sites}
    {v : Profile} {e w : Grid} {B : Goal} {u : Board} {z' : Tile} {o : Option Sq} {turn : Bool}


open Shift Attack

def options := [393,291,78,228,170,394,163,169,298,142,172,226,106,323,389,
  269,332,197,326,225,101,330,353,354,99,165,396,141,270]

def exception (b h p : Sq) :=
  ([1,3,5,7] : List Sq).contains b && (h.val%2==0) && (p.val%2==0) &&
    (h≠4 && p≠4 && h≠p) && aligns (fun i => i==h || i==p || i.val+b.val==8)

def extend (m : Nat) (x i : Sq) := member m i || i==x

set_option synthInstance.maxSize 2500 in
set_option maxHeartbeats 6000000 in
theorem offer : ∀ b h p : Sq, b≠4 → others 4 b h → others 4 b p →
    exception b h p=false →
    ∃ m∈options, member m b=false ∧ member m h=false ∧ member m 4=false ∧
      (p=h ∨ member m p=true) ∧ countCode m=4 ∧ aligns (extend m h)=false ∧
      ((b.val+h.val=8 ∧ aligns (extend m b)=true ∧ aligns (extend m 4)=true) ∨
       (¬through 4 b h ∧ (aligns (extend m b)=false ∨ ∀ i, through b h i → i=p))) := by
  unfold others through touches
  decide +kernel

end Three
end
end UT3.Kernel
