import UT3.Kernel.Clamp

/-! Certificates for the local nine-square geometry only. m codes S. p=h means no postponed offer. k=b means no deletion. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Three
open Guard Late

variable {a b c d f g h i j k p q r t x y z : Sq} {m n l : Nat} {Z U W S T R V L : Sites}
    {v : Profile} {e w : Grid} {B : Goal} {u : Board} {z' : Tile} {o : Option Sq} {turn : Bool}


open Shift Attack Prefix

def routeMask (m : Nat) : Sites := fun i => member m i=true
def extend2 (m : Nat) (i j r : Sq) : Bool := extend m i r || r==j
def gaps (m : Nat) (b k i : Sq) : Bool := !(member m i || i==b || i==k)

def Fork (c P Q : Prop) := (c → P) ∧ (¬c → Q)

def LastCheck (b h x y z p k : Sq) (m : Nat) : Prop :=
  Fork (p=h) (aligns (extend m h)=false)
    (trio x y z p ∧ member m p=true ∧ aligns (listed m p h)=false) ∧
  Fork (b.val+h.val=8) (
     k=b ∧ aligns (extend m 4)=true ∧
       Fork (p=h) (∀ i, ordinary b h i → member m i=false → aligns (extend2 m i b)=true)
         (aligns (extend m b)=true))
   (
     (k=b ∨ (ordinary b h k ∧ trio x y z k ∧ ∀ d : Sq, b.val+d.val=8 → ¬through h k d)) ∧
     (p=h ∨ aligns (gaps m b k)=false) ∧
     ((p=h ∧ k=b) ∨ aligns (extend m b)=false ∨
       ∀ i, ordinary b h i → ¬trio x y z i → ¬through b h i))

def Test (b h x y z : Sq) (s : Nat × Sq × Sq) : Prop :=
  let (m,p,k) := s
  member m b=false ∧ member m h=false ∧ member m 4=false ∧ member m k=false ∧
  countCode m=4 ∧ aligns (member m)=false ∧
  (∀ i, ordinary b h i → i≠k → member m i=false → ¬trio x y z i) ∧ LastCheck b h x y z p k m

set_option synthInstance.maxSize 4000 in
instance checkSet (b h x y z p k : Sq) (m : Nat) : Decidable (LastCheck b h x y z p k m) := by
  unfold LastCheck Fork trio ordinary outer others through touches
  infer_instance

set_option synthInstance.maxSize 4000 in
instance testSet (b h x y z : Sq) (s : Nat × Sq × Sq) : Decidable (Test b h x y z s) := by
  obtain ⟨m,p,k⟩ := s
  unfold Test trio ordinary outer others
  dsimp
  infer_instance

theorem extend_no (no : aligns (extend m i)=false) :
    noLine (plus (routeMask m) i) := by
  intro l hl hit
  have := (extend_iff m i).mpr ⟨l,hl,hit⟩
  grind

theorem extend_yes (yes : aligns (extend2 m i j)=true) :
    Far.lineOf (plus (plus (routeMask m) i) j) := by
  obtain ⟨l,hl,ok⟩ := List.any_eq_true.mp yes
  refine ⟨l,hl,(touch_three _).mpr ?_⟩
  simpa [plus,routeMask,extend2,extend,and_assoc] using ok

def Missing (b h x y z : Sq) (U : Sites) :=
  ∀ i, ordinary b h i → (¬U i ↔ trio x y z i)

end Three
end
end UT3.Kernel
