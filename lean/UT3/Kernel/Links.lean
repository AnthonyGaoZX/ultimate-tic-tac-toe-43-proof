import UT3.Kernel.OneSpare

/-! The paired part of the six ordinary fields can lose a link at each detour. Two exceptional fields keep directed links f→a→g→c→t. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Cross
open Guard Late Prefix Shift Attack Three

variable {a b c d f g h i j k p q r t x y z : Sq} {m n l : Nat} {Z U W S T R V L P D J K : Sites}
    {v : Profile} {e w : Grid} {B : Goal} {u : Board} {z' : Tile} {o : Option Sq} {turn : Bool}


structure Links (w : Grid) (W : Sites) (m : Nat) : Prop where
  src : ∀ i j, w i j → W i
  sym : Sym w
  loops : ∀ i, W i → w i i
  reach : ∀ i, W i → ∀ T : Sites, (∀ j, T j → W j) → size T ≤ supply w T i+m

theorem Links.full (W : Sites) : Links (clique W) W 0 :=
  by
    refine ⟨fun _ _ s => s.1,fun _ _ => And.comm,fun _ wi => ⟨wi,wi⟩,?_⟩
    intro i wi T sub
    rw [Nat.add_zero]
    apply size_mono
    exact fun _ ti => ⟨⟨wi,sub _ ti⟩,ti⟩

theorem Links.take (s : Links w W m) (ij : i≠j) : Links (both w i j) W (m+1) := by
  refine ⟨fun _ _ y => s.src _ _ y.1.1,?_,?_,?_⟩
  · intro p q
    have := s.sym p q
    unfold both erase;grind
  · intro p wp
    exact ⟨⟨s.loops _ wp,by grind⟩,by grind⟩
  intro p wp T sub
  have := s.reach p wp T sub
  have := oneLost w T p ij
  omega

theorem Links.close (s : Links w W m) (v : Bounds e f g W)
    (keep : ∀ i j, j≠x → w i j → e i j) : Dense e f g W x m := by
  refine ⟨v,fun i wi ix => keep _ _ ix (s.loops _ wi),?_⟩
  intro i wi T sub no
  apply Nat.le_trans (s.reach i wi T sub)
  apply Nat.add_le_add_right
  apply size_mono
  exact fun j y => ⟨keep i j (fun eq => no (eq ▸ y.2)) y.1,y.2⟩

theorem Ceiling.widen (s : Ceiling P T v) (p : ∀ i, P i → S i) (t : ∀ i, T i → U i) :
    Ceiling S U v := by
  intro i no
  obtain ⟨le,miss⟩ := s i (fun y => no (p i y))
  exact ⟨le,fun a => miss (fun tt => a (t i tt))⟩

def weave (w : Grid) (f g a c t : Sq) (U V : Sites) : Grid :=
  fun i j => w i j ∨ (i=f ∧ U j) ∨ (j=f ∧ U i) ∨ (i=g ∧ V j) ∨ (j=g ∧ V i) ∨
    (i=f ∧ j=a) ∨ (i=a ∧ j=g) ∨ (i=g ∧ j=c) ∨ (i=c ∧ j=t)

def limited (f g a : Sq) (S : Sites) (z : Sq) (v : Profile) :=
  Ceiling (fun i => S i ∨ pair f g i) (plus S z) v ∨ Ceiling (plus S a) (plus S z) v

theorem limited.none : limited f g a S z nilV := .inl Ceiling.zero

theorem limited.step (u : limited f g a S z v) (sx : S x) : limited f g a S z (add x v) :=
  u.imp (fun q => q.step (.inl sx)) (fun q => q.step (.inl sx))

structure Shape (f g a c t : Sq) (W S : Sites) (z : Sq) : Prop
    extends Layout g f W (plus S z) where
  wa : W a
  wc : W c
  ac : a≠c
  na : ¬plus S z a
  nc : ¬plus S z c
  tip : t=g ∨ t=f
  nz : ¬S z

structure Stage (w : Grid) (f g a c t : Sq) (W S : Sites) (z : Sq) (U V : Sites) (m : Nat) : Prop
    extends Shape f g a c t W S z, Links w W m where
  uv : ∀ i, U i → V i
  cover : ∀ i, V i → plus S z i
  uz : U z

theorem Stage.side (s : Stage w f g a c t W S z U V m) (i : Sq) (vi : V i) :
    W i ∧ i≠a ∧ i≠c ∧ i≠f ∧ i≠g := by
  have y := s.cover _ vi
  have wi := s.sub _ y
  have := s.na
  have := s.nc
  have := s.nb
  have := s.nh
  exact ⟨wi,by grind,by grind,by grind,by grind⟩

theorem Stage.limits (s : Stage w f g a c t W S z U V m) :
    size U ≤ 4 ∧ size V ≤ 4 := by
  have le := size_mono s.uv
  have v := size_mono s.cover
  have := s.four;omega

theorem Stage.rows (s : Stage w f g a c t W S z U V m) :
    weave w f g a c t U V f=plus U a ∧ weave w f g a c t U V g=plus V c := by
  have fg := s.bh
  have na := s.na
  have nc := s.nc
  have nf := s.nb
  have ng := s.nh
  have wa := s.wa
  have wc := s.wc
  have zero : ∀ i, ¬w f i := fun i y => nf (s.src _ _ y)
  have zero' : ∀ i, ¬w g i := fun i y => ng (s.src _ _ y)
  have uf : ¬U f := fun y => (s.side _ (s.uv _ y)).2.2.2.1 rfl
  have ug : ¬U g := fun y => (s.side _ (s.uv _ y)).2.2.2.2 rfl
  have vf : ¬V f := fun y => (s.side _ y).2.2.2.1 rfl
  have vg : ¬V g := fun y => (s.side _ y).2.2.2.2 rfl
  constructor <;> funext <;> unfold weave plus <;> grind


theorem Stage.inputs (s : Stage w f g a c t W S z U V m) (i : Sq) :
    (weave w f g a c t U V i f ↔ U i ∨ i=c ∧ t=f) ∧
    (weave w f g a c t U V i g ↔ V i ∨ i=a ∨ i=c ∧ t=g) := by
  have fg := s.bh
  have nf := s.nb
  have ng := s.nh
  have wa := s.wa
  have wc := s.wc
  have wf : ¬w i f := fun y => nf (s.src _ _ ((s.sym _ _).mp y))
  have wg : ¬w i g := fun y => ng (s.src _ _ ((s.sym _ _).mp y))
  have uf : ¬U f := fun y => (s.side _ (s.uv _ y)).2.2.2.1 rfl
  have ug : ¬U g := fun y => (s.side _ (s.uv _ y)).2.2.2.2 rfl
  have vf : ¬V f := fun y => (s.side _ y).2.2.2.1 rfl
  have vg : ¬V g := fun y => (s.side _ y).2.2.2.2 rfl
  unfold weave;grind

theorem Stage.bounds (s : Stage w f g a c t W S z U V m) :
    Bounds (weave w f g a c t U V) f g W := by
  refine ⟨s.bh,s.nb,s.nh,s.six,?_⟩
  intro i j slot
  have wi := s.src i j
  have wa := s.wa
  have wc := s.wc
  have vc (r : V i) := (s.side _ r).1
  have uc (r : U i) := vc (s.uv _ r)
  unfold weave at slot;grind

theorem Stage.tail (s : Stage w f g a c t W S z U V m) :
    ∀ i j, W i → weave w f g a c t U V i j → W j ∨ j=f ∨ j=g := by
  intro i j wi slot
  have nf := s.nb
  have ng := s.nh
  have tip := s.tip
  have wj (q : w i j) := s.src j i ((s.sym _ _).mp q)
  unfold weave at slot;grind

theorem Stage.counts (s : Stage w f g a c t W S z U V m) :
    Kernel.size (weave w f g a c t U V f)=Kernel.size U+1 ∧
    Kernel.size (weave w f g a c t U V g)=Kernel.size V+1 := by
  rw [s.rows.1,s.rows.2]
  exact ⟨insert_eq (S:=U) (p:=a) (fun y => s.na (s.cover _ (s.uv _ y))),
    insert_eq (S:=V) (p:=c) (fun y => s.nc (s.cover _ y))⟩

end Cross
end
end UT3.Kernel
