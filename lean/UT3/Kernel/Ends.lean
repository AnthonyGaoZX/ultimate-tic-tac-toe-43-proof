import UT3.Kernel.Quick

/-! At most three previous ordinary destinations when the opposite loop d is fresh. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Three
open Guard Late

variable {a b c d f g h i j k p q r t x y z : Sq} {m n l : Nat} {Z U W S T R V L : Sites}
    {v : Profile} {e w : Grid} {B : Goal} {u : Board} {z' : Tile} {o : Option Sq} {turn : Bool}


open Prefix Shift Attack

def hit3 (x y z i : Sq) := i==x || i==y || i==z

def Wrap (b h x y z : Sq) :=
  ∃ m ∈ [360,390,195,45], member m b=false ∧ member m h=false ∧ member m 4=false ∧
    countCode m=4 ∧ aligns (member m)=false ∧
    (∀ i, trio x y z i → member m i=true) ∧
    aligns (gaps m b b)=false ∧ ∃ p : Sq, trio x y z p ∧ aligns (listed m p h)=false

def Threat (b h x y z : Sq) :=
  aligns (hit3 x y z)=true ∧
    ∃ k j : Sq, ordinary b h k ∧ trio x y z k ∧ ordinary b h j ∧ j≠k ∧ aligns (hit3 k j b)=true

set_option maxRecDepth 5000 in
set_option maxHeartbeats 21000000 in
set_option synthInstance.maxSize 4000 in
theorem checkEnds : ∀ b : Sq, b≠4 → ∀ h, others 4 b h → b.val+h.val=8 →
    ∀ x, ordinary b h x → ∀ y, ordinary b h y → x<y →
      ∀ z, ordinary b h z → y<z → Test b h x y z (readPlan b h x y z) ∨
        Wrap b h x y z ∨ Threat b h x y z := by
  unfold Wrap Threat trio ordinary outer others
  decide +kernel

theorem trio_yes (a : aligns (hit3 x y z)=true) : Far.lineOf (trio x y z) := by
  obtain ⟨l,hl,ok⟩ := List.any_eq_true.mp a
  refine ⟨l,hl,(touch_three _).mpr ?_⟩
  simpa [trio,hit3,and_assoc,or_assoc] using ok

theorem Returned.wrap (t : Returned u b h U) (op : Opposite b h)
    (miss : Missing b h x y z U) (w : Wrap b h x y z) :
    ¬Force (2*(4+size U)) false u := by
  obtain ⟨m,_,mb,mh,m4,num,nl,onS,wall,p,hp,early⟩ := w
  have g := square4 (Ne.symm op.1.1) t.hb mb mh m4 num
  have a : Sequence4 h b (ordinary b h) (routeMask m) p := by
    refine ⟨g,onS p hp,?_,trimSet _ nl⟩
    exact (trimSet _ early).sub (fun _ z => by simpa [routeMask,listed,plus,without] using z)
  apply t.edge op a ((miss p (g.sub _ a.sp)).mpr hp)
  · intro i wi ns
    exact Classical.byContradiction fun no => ns (onS i ((miss _ wi).mp no))
  apply (trimSet _ wall).sub
  intro i hi
  simpa [gaps,routeMask] using hi

theorem Returned.triple (t : Returned u b h U) (op : Opposite b d) (count : size U=3)
    (wx : ordinary b h x) (wy : ordinary b h y) (wz : ordinary b h z) (xy : x<y) (yz : y<z)
    (miss : Missing b h x y z U) : ¬Force (2*(4+size U)) false u := by
  have b4 := Ne.symm op.1.1
  have main (v : Test b h x y z (readPlan b h x y z)) :
      ¬Force (2*(4+size U)) false u :=
    fun win => t.perform op (by omega) miss v (win.weaken (by omega))
  by_cases eq : b.val+h.val=8
  · have op' := (opposites _ _).mpr ⟨b4,eq⟩
    rcases checkEnds _ b4 _ t.hb eq _ wx _ wy xy _ wz yz with v|w|⟨a,k,j,wk,tk,wj,jk,col⟩
    · exact main v
    · exact t.wrap op' miss w
    obtain ⟨l,hl,all⟩ := trio_yes a
    have line : Far.lineOf (rest2 (ordinary b h) U) := by
      refine ⟨l,hl,?_⟩
      intro i hi
      have hot := all _ hi
      have wi : ordinary b h i := by unfold trio at hot;grind
      exact ⟨wi,(miss _ wi).mpr hot⟩
    apply t.quick op' line wk ((miss _ wk).mpr tk) wj jk
    rw [show plus (pair k j) b=trio k j b by funext;unfold plus pair trio;grind]
    exact trio_yes col
  exact main (checkThree _ b4 _ t.hb eq _ wx _ wy xy _ wz yz)

#print axioms Returned.triple

end Three
end
end UT3.Kernel
