import UT3.Kernel.Fork

/-! Two forms of ply 24 share one graph. From p there are two exits to b,d and six ordinary choices. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Cross
open Guard Late Prefix Shift Attack Three

variable {a b c d f g h i j k p q r t x y z : Sq} {m n l : Nat} {Z U W S T R V L P D J K : Sites}
    {v : Profile} {e w : Grid} {B : Goal} {u : Board} {z' : Tile} {o : Option Sq} {turn : Bool}


def entry (f g d k p : Sq) (W J : Sites) : Grid :=
  fun i j => (W i ∧ W j) ∨ (i=f ∧ J j) ∨ (j=f ∧ J i) ∨ (i=g ∧ J j) ∨ (j=g ∧ J i) ∨
    (i=g ∧ j=p) ∨ (i=p ∧ j=g) ∨ (i=f ∧ j=k) ∨ (i=k ∧ j=d) ∨ (i=p ∧ j=f)

structure Dual (b d f g k p : Sq) (W J : Sites) : Prop where
  op : Opposite b d
  mode : f=b ∧ g=d ∨ f=d ∧ g=b
  ordinaryEq : W=ordinary b d
  fourEq : J=left4 W p k
  wk : W k
  wp : W p
  pk : p≠k

theorem Dual.flags (s : Dual b d f g k p W J) :
    (f=b ∧ g=d ∨ f=d ∧ g=b) ∧ b≠d ∧ ¬W b ∧ ¬W d ∧ W p ∧ W k ∧ p≠k ∧
    ¬J b ∧ ¬J d ∧ ¬J k ∧ ¬J p := by
  have nb : ¬W b := by rw [s.ordinaryEq];simp [ordinary,outer,others]
  have nd : ¬W d := by rw [s.ordinaryEq];simp [ordinary,outer]
  refine ⟨s.mode,s.op.1.2.2,nb,nd,s.wp,s.wk,s.pk,?_⟩
  rw [s.fourEq];simp [left4,without,nb,nd]

theorem Dual.sub (s : Dual b d f g k p W J) (i : Sq) (ji : J i) : W i := by
  rw [s.fourEq] at ji;exact ji.1.1

theorem Dual.six (s : Dual b d f g k p W J) : size W=6 := by
  rw [s.ordinaryEq];exact s.op.ordinary6

theorem Dual.four (s : Dual b d f g k p W J) : size J=4 := by
  rw [s.fourEq];exact left_size s.six s.wp s.wk s.pk

theorem Dual.bounds (s : Dual b d f g k p W J) : Bounds (entry f g d k p W J) b d W := by
  have flags := s.flags
  refine ⟨by grind,by grind,by grind,s.six,?_⟩
  intro i j y
  have := s.sub i
  unfold entry at y;grind

theorem Dual.ready (s : Dual b d f g k p W J) :
    ∀ i, W i → (¬J i ↔ i=p ∨ i=k) := by
  rw [s.fourEq];unfold left4 without;grind

theorem Dual.dests (s : Dual b d f g k p W J) (i : Sq) :
    entry f g d k p W J p i ↔ W i ∨ i=f ∨ i=g := by
  have := s.flags
  unfold entry;grind

def bend (e : Grid) (j p : Sq) (D : Sites) :=
  clip (erase (both e p j) j j) j D

theorem Dual.bendFull (s : Dual b d f g k p W J) :
    Dense (bend (entry f g d k p W J) j p D) b d W j (size (fun i => W i ∧ D i)+1) := by
  refine ⟨s.bounds.sub (fun _ _ y => y.1.1.1.1),?_,?_⟩
  · intro i wi ij
    unfold bend clip both erase entry;grind
  intro i wi T sub no
  let A := without T p
  let L : Sites := fun a => A a ∧ ¬D a
  have direct (a : Sq) (la : L a) : bend (entry f g d k p W J) j p D i a := by
    have wa := sub _ la.1.1
    have aj : a≠j := fun v => no (v ▸ la.1.1)
    have ap := la.1.2
    have da := la.2
    unfold bend clip both erase entry;grind
  have reach : size L ≤ supply (bend (entry f g d k p W J) j p D) T i :=
    size_mono fun _ z => ⟨direct _ z,z.1.1⟩
  have lower : size T ≤ size A+1 := drop_le T p
  have eq := partition A D
  have lost : size (fun i => A i ∧ D i) ≤ size (fun i => W i ∧ D i) :=
    size_mono fun _ y => ⟨sub _ y.1.1,y.2⟩
  unfold L at reach;omega


theorem Dual.length (s : Dual b d f g k p W J) :
    size (entry f g d k p W J d) = 5 := by
  have flags := s.flags
  rcases s.mode with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have eq : entry f g g k p W J g=plus J p := by funext;unfold entry plus;grind
    have add : size (plus J p)=size J+1 := insert_eq (by grind)
    rw [eq,add,s.four]
  have eq : entry f g f k p W J f=plus J k := by funext;unfold entry plus;grind
  have add : size (plus J k)=size J+1 := insert_eq (by grind)
  rw [eq,add,s.four]

theorem Dual.cost (s : Dual b d f g k p W J) (wj : W j)
    (time : n+size D≤7+bit (j=p)) :
    n+(size (fun i => W i ∧ D i)+1) ≤
      size (bend (entry f g d k p W J) j p D d)+size (without J j) := by
  let E := entry f g d k p W J
  have flags := s.flags
  have val := size_decomp D d
  have delta : size (fun i => W i ∧ D i)≤size (fun i => D i ∧ i≠d) :=
    size_mono (by grind)
  have large : 3+bit (j=p) ≤ size (without J j) := by
    by_cases jp : j=p
    · have eq : without J j=J := by funext;unfold without;grind
      rw [eq,s.four,bit_true jp];decide
    rw [bit_false jp]
    have := s.four
    have step : size J≤size (without J j)+1 := drop_le _ _
    omega
  have row : 5 ≤ size (bend E j p D d)+bit (D d) := by
    have num : size (E d)=5 := s.length
    by_cases loss : D d
    · have bound : size (E d) ≤ size (without (E d) j)+1 := drop_le _ _
      have sub : size (without (E d) j) ≤ size (bend E j p D d) := by
        apply size_mono;unfold without bend both clip erase;grind
      rw [bit_true loss];omega
    have sub : size (E d)≤size (bend E j p D d) := by
      apply size_mono;unfold bend both clip erase;grind
    omega
  unfold E at row;omega


theorem Dual.afterJ (s : Dual b d f g k p W J) (wj : W j)
    (allowed : f=d ∨ j≠k) (empty : j=p → ∀ i, ¬D i)
    (time : n+size D≤7+bit (j=p)) :
    let F := bend (entry f g d k p W J) j p D
    Defend n F (aim F p) (Ceiling (pair b d) J) := by
  let F := bend (entry f g d k p W J) j p D
  have den : Dense F b d W j (size (fun i => W i ∧ D i)+1) := s.bendFull
  have count := s.cost wj time
  change n+(size (fun i => W i ∧ D i)+1)≤size (F d)+size (without J j) at count
  have flags := s.flags
  have nd : ¬F d d := by unfold F bend clip both erase entry;grind
  have give : F p f := by unfold F bend clip both erase entry;grind
  have room (i : Sq) (ti : without J j i) : F b i := by
    have := s.sub i ti.1
    unfold without at ti
    unfold F bend clip both erase entry;grind
  have few : size (without J j)≤4 :=
    Nat.le_trans (size_mono (T:=J) (fun _ v => v.1)) (Nat.le_of_eq s.four)
  have sub : ∀ i, without J j i → W i := fun _ t => s.sub _ t.1
  dsimp only
  intro B play
  by_cases fd : f=d
  · have offer : F p d := fd ▸ give
    have mirror (i : Sq) : F d i ↔ erase F p d i d := by
      unfold F bend clip both erase entry;grind
    obtain ⟨v,hv,c⟩ := den.flip.into sub (by simp [without]) few nd mirror room count
      offer (by grind) _ play
    exact ⟨v,hv,Ceiling.cap c (.inr rfl) (fun _ y => y.1)⟩
  have fb : f=b := by grind
  have gd : g=d := by grind
  have jk := allowed.resolve_left fd
  have offer : F p b := fb ▸ give
  have ready : F b k := by unfold F bend clip both erase entry;grind
  have active := play.next offer ⟨k,ready,by grind⟩
  let E := erase F p b
  have de : Dense E b d W j (size (fun i => W i ∧ D i)+1) :=
    den.restrict (fun _ _ y => y.1) (fun _ _ _ _ z => ⟨z,by grind⟩)
  have jump : Jump E b d k := by
    refine ⟨by grind,by grind,⟨ready,by grind⟩,?_,?_,fun x => nd x.1,?_,?_⟩
    · unfold E F bend clip both erase entry;grind
    · unfold E F bend clip both erase entry;grind
    · unfold E F bend clip both erase entry;grind
    intro i ik y
    unfold E F bend clip both erase entry at y ⊢
    grind
  have last (i : Sq) : E d i ↔ E i d ∧ i≠k := by
    unfold E F bend clip both erase entry;grind
  have same : E d=F d := by funext;unfold E erase;grind
  obtain ⟨v,hv,c⟩ := de.pathway jump last sub (by simp [without])
    (by unfold without;grind) few (fun i ti => ⟨room i ti,by grind⟩) (n:=n)
    (by rw [same];omega) _ active
  exact ⟨_,hv,c.widen (fun _ y => y) (fun _ y => y.1)⟩

#print axioms Dual.afterJ

end Cross
end
end UT3.Kernel
