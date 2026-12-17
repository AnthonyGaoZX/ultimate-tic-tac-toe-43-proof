import UT3.Kernel.Port

/-! All ply-24 continuations after every optimal prefix. The two preceding exits may be either or both special. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Cross
open Guard Late Prefix Shift Attack Three

variable {a b c d f g h i j k p q r t x y z : Sq} {m n l : Nat} {Z U W S T R V L P D J K : Sites}
    {v : Profile} {e w : Grid} {B : Goal} {u : Board} {z' : Tile} {o : Option Sq} {turn : Bool}


variable {path : List Sq}

def src24 (b d : Sq) (K : Sites) (k : Sq) (m : Move) : Sq :=
  if K 4 ∨ K d then (if without K k 4 ∨ without K k d then b else d) else m.2

def dest24 (b d : Sq) (K : Sites) (k : Sq) (m : Move) : Sites :=
  if K 4 ∨ K d then
    (if without K k 4 ∨ without K k d then without K k else ordinary b d)
  else if m.2=b then ordinary b d else without (ordinary b d) k

def Receipt (u : Board) (b d : Sq) (T : Sites) (f : Sq) (W : Sites) : Prop :=
  (∀ i p, (i,p)∈u.moves ↔ i=f ∧ W p) ∧
  ∀ p, W p → ExactLeft (horizon24 b d T p) true (u.play false (f,p))

theorem usual (wp : ordinary b d p) : horizon24 b d T p=19 := by
  have slow : ¬fast24 b d T p := fun z => z.1.elim wp.1.1 wp.2
  rw [horizon24,ite_eq_right slow]

theorem Port.receipt (s : Port u b d k f) (high : Force 20 false u) :
    Receipt u b d T f (ordinary b d) :=
  ⟨s.moves,fun p wp => by rw [usual wp];exact s.exact wp high⟩

theorem late24 (t : Duel u b d T (ordinary b d)) (num : size T=5) (high : Force 20 false u) :
    Receipt u b d T d (ordinary b d) := by
  have sub := t.left
  obtain ⟨k,wk,missing,only⟩ := oneMissing sub (by rw [t.op.ordinary6,num])
  have eq : T=without (ordinary b d) k := by funext;unfold without;grind
  rw [eq] at t
  exact (Port.afterSecond t wk).receipt high

theorem fromFrame (s : Three.Frame u b d K) (six : size K=6) (ok : K k)
    (high : Force 20 false (nextBoard u b d K k)) :
    let T := without K k
    Receipt (nextBoard u b d K k) b d T (if T 4 ∨ T d then b else d)
      (if T 4 ∨ T d then T else ordinary b d) := by
  have g := (s.play (by omega) ok (fun _ => s.freeLast six)).2
  have drop : size (without K k)+1=size K := drop_eq ok
  have num : size (without K k)=5 := by omega
  dsimp only
  by_cases yes : without K k 4 ∨ without K k d
  · have f := g.1 yes
    rw [ite_eq_left yes,ite_eq_left yes]
    exact ⟨f.moves,fun _ y => f.at24 num y⟩
  rw [ite_eq_right yes,ite_eq_right yes]
  exact late24 (g.2 (by grind)) num high

theorem fromDuel (t : Duel u b d (ordinary b d) (ordinary b d)) (wk : ordinary b d k)
    (high : Force 20 false (pairPlay u d k k d)) :
    Receipt (pairPlay u d k k d) b d T d (without (ordinary b d) k) := by
  have r := (t.repeat wk wk).2
  have count : size (without (ordinary b d) k)+1=6 := (drop_eq wk).trans t.op.ordinary6
  refine ⟨routes r (by omega),?_⟩
  intro p rp
  obtain ⟨leg,low⟩ := switchback t wk rp.1 rp.2
  rw [usual rp.1]
  exact ⟨pass high r.live leg,fun n lt win => low (win.weaken (by omega))⟩

theorem twentyFourth (nd : path.Nodup) (nc : 4∉path) (len : path.length=7)
    (b4 : b≠4) (sum : b.val+d.val=8) (fresh : b∉path) (ib : i≠b) (jb : j≠b) (ji : j≠i)
    (ok : rest21 b i j k) {m : Move} (eligible : options23 b d (rest21 b i j) k m) :
    let K := rest21 b i j
    let u := after21 path b d i j
    let w := (u.play false (source22 b d K,k)).play true m
    ExactLeft 20 false w ∧ Receipt w b d (without K k) (src24 b d K k m) (dest24 b d K k m) := by
  have op := (opposites _ _).mpr ⟨b4,sum⟩
  have high := ((twelfth nd nc len b4 sum fresh ib jb ji).2.2 k ok).2.2 m eligible
  obtain ⟨_,_,_,six,out⟩ := (eleventh nd nc len b4 sum fresh ib).2.2 j jb ji
  refine ⟨high,?_⟩
  by_cases yes : rest21 b i j 4 ∨ rest21 b i j d
  · simp only [options23,source22,src24,dest24,yes,ite_true] at eligible high ⊢
    subst m
    exact fromFrame (out.1 yes) six ok high.1
  have no : ¬rest21 b i j 4 ∧ ¬rest21 b i j d := by grind
  obtain ⟨_,_,eq,_⟩ := dual21 (path:=path) op no.1 no.2 ji
  have wk : ordinary b d k := by rw [← eq];exact ok
  have t := out.2 no
  rw [eq] at t
  simp only [options23,source22,src24,dest24,yes,ite_false] at eligible high ⊢
  rcases eligible with rfl|rfl
  · simp only [ite_true]
    exact (Port.afterChoice t wk).receipt high.1
  simp only [Ne.symm op.1.2.2,ite_false]
  exact fromDuel t wk high.1

#print axioms twentyFourth

end Cross
end
end UT3.Kernel
