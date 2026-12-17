import UT3.Kernel.Corridor

/-! An unpaired path f,a,g lets X leave f but immediately enters g. A four-cycle reduces to the path after one crossing. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Cross
open Guard Late Prefix Shift Attack Three

variable {a b c d f g h i j k p q r t x y z : Sq} {m n l : Nat} {Z U W S T R V L P D J K : Sites}
    {v : Profile} {e w : Grid} {B : Goal} {u : Board} {z' : Tile} {o : Option Sq} {turn : Bool}


structure Jump (e : Grid) (f g a : Sq) : Prop where
  af : a≠f
  ag : a≠g
  first : e f a
  second : e a g
  left : ¬e f f
  right : ¬e g g
  across : ¬e f g
  paired : ∀ i, i≠a → e f i → e i f

def firstExit (e : Grid) (f a : Sq) (D : Sites) := erase (clip e f D) f a

theorem Dense.exit1 (s : Dense e f g W x m) : Dense (firstExit e f a D) f g W x m := by
  refine s.restrict (fun _ _ z => z.1.1) ?_
  have nf := s.nf
  intro i j wi wj y
  unfold firstExit erase clip;grind

theorem Dense.pathway (s : Dense e f g W x m) (q : Jump e f g a)
    (endG : ∀ i, e g i ↔ e i g ∧ i≠a)
    (sub : ∀ i, T i → W i) (nx : ¬T x) (na : ¬T a) (few : size T≤4)
    (room : ∀ i, T i → e f i) (time : n+m≤1+size (e g)+size T) :
    Secure n e (some f) (Ceiling (pair f g) T) := by
  intro B play
  rcases sweep q.left q.first q.paired play with ⟨v,hv,alone⟩|⟨D,prior,paid,send⟩
  · exact ⟨v,hv,Ceiling.single alone (.inl rfl)⟩
  let F := firstExit e f a D
  let R := rest2 T D
  have dg : ¬D g := fun y => q.across (prior _ y).2
  have fg := s.fg
  have af := q.af
  have ag := q.ag
  have same : F g=e g := by funext;unfold F firstExit erase clip;grind
  have give : F a g := by
    have := q.second
    unfold F firstExit erase clip;grind
  have mirror (i : Sq) : F g i ↔ erase F a g i g := by
    rw [same,endG]
    unfold F firstExit erase clip
    grind
  have place (i : Sq) (ri : R i) : F f i := by
    have full := room i ri.1
    have ia : i≠a := fun v => na (v ▸ ri.1)
    have fi : i≠f := fun v => s.nf (v ▸ sub _ ri.1)
    have := ri.2
    unfold F firstExit erase clip;grind
  have too : size T≤size R+size D := by
    have eq := partition T D
    have small : size (fun i => T i ∧ D i)≤size D := size_mono (fun _ z => z.2)
    unfold R rest2;omega
  have rsub : ∀ i, R i → T i := fun _ v => v.1
  have den : Dense F g f W x m := s.exit1.flip
  obtain ⟨v,hv,cap⟩ := den.into (n:=n-(size D+1)) (T:=R)
    (fun _ z => sub _ z.1) (fun z => nx z.1) (Nat.le_trans (size_mono rsub) few)
    (by rw [same];exact q.right) mirror place (by rw [same];omega) give ag _ send
  exact ⟨_,hv,Ceiling.jumps (Ceiling.cap cap (.inr rfl) rsub) (.inl rfl)⟩

#print axioms Dense.pathway


theorem Dense.cycle (s : Dense e f g W x m) (q : Jump e f g a) (p : Jump e g f c)
    (ac : a≠c) (ga : ¬e g a) (af : ¬e a f)
    (endF : ∀ i, e f i ↔ i=a ∨ (e i f ∧ i≠c))
    (sub : ∀ i, T i → W i) (nx : ¬T x) (nc : ¬T c) (few : size T≤4)
    (room : ∀ i, T i → e g i) (time : n+m≤1+size (e f)+size T) :
    Secure n e (some f) (Ceiling (pair f g) T) := by
  intro B play
  rcases sweep q.left q.first q.paired play with ⟨v,hv,alone⟩|⟨D,prior,paid,send⟩
  · exact ⟨v,hv,Ceiling.single alone (.inl rfl)⟩
  let F := firstExit e f a D
  let A := erase F a g
  have dg : ¬D g := fun y => q.across (prior _ y).2
  have dc : ¬D c := by
    intro y
    have := (endF c).mp (prior _ y).2
    grind
  have fg := s.fg
  have nf := s.nf
  have ng := s.ng
  have af' := q.af
  have ag := q.ag
  have cf := p.ag
  have cg := p.af
  have give : F a g := by
    have := q.second
    unfold F firstExit erase clip;grind
  have same : A g=e g := by funext;unfold A F firstExit erase clip;grind
  have den : Dense A g f W x m := by
    apply (s.exit1 (D:=D) (a:=a)).flip.restrict (fun _ _ z => z.1)
    intro i j wi wj y
    exact ⟨y,by grind⟩
  have back : Jump A g f c := by
    refine ⟨cg,cf,by rw [same];exact p.first,?_,by rw [same];exact p.left,
      fun y => p.right y.1.1.1,by rw [same];exact p.across,?_⟩
    · have := p.second
      unfold A F firstExit erase clip;grind
    intro i ic slot
    rw [same] at slot
    have := p.paired i ic slot
    unfold A F firstExit erase clip;grind
  have done (i : Sq) : A f i ↔ A i f ∧ i≠c := by
    have := q.left
    have := endF i
    unfold A F firstExit erase clip;grind
  have low : size (e f) ≤ size (A f)+size D+1 := by
    have loss : size (e f)≤size (without (e f) a)+1 := drop_le _ _
    have eq := partition (without (e f) a) D
    have small : size (fun i => without (e f) a i ∧ D i) ≤ size D := size_mono fun _ y => y.2
    have more : size (fun i => without (e f) a i ∧ ¬D i) ≤ size (A f) := by
      apply size_mono
      have := q.left
      unfold A F firstExit erase clip without;grind
    omega
  have next := send.next give ⟨c,back.first⟩
  obtain ⟨v,hv,cap⟩ := den.pathway back done sub nx nc few
    (fun i ti => by rw [same];exact room i ti) (n:=n-(size D+1)) (by omega) _ next
  have c' : Ceiling (pair f g) T v := fun i z => cap i (fun y => z (Or.symm y))
  exact ⟨_,hv,c'.jumps (.inl rfl)⟩

#print axioms Dense.cycle

end Cross
end
end UT3.Kernel
