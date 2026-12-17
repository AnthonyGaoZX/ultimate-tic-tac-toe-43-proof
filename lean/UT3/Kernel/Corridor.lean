import UT3.Kernel.AtB24

/-! Two exceptional fields f,g and six ordinary fields W. X can be kept on f,g with only isolated visits to T. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Cross
open Guard Late Prefix Shift Attack Three

variable {a b c d f g h i j k p q r t x y z : Sq} {m n l : Nat} {Z U W S T R V L P D J K : Sites}
    {v : Profile} {e w : Grid} {B : Goal} {u : Board} {z' : Tile} {o : Option Sq} {turn : Bool}


def Ceiling (P T : Sites) (v : Profile) :=
  ∀ i, ¬P i → v i ≤ 1 ∧ (¬T i → v i = 0)

theorem Ceiling.zero : Ceiling P T nilV := by simp [Ceiling,nilV]

theorem Ceiling.step (t : Ceiling P T v) (pi : P i) : Ceiling P T (add i v) := by
  intro j no
  have ne : j≠i := fun y => no (y.symm ▸ pi)
  rw [add_other ne];exact t j no

theorem Ceiling.jumps (t : Ceiling P T v) (pi : P i) : Ceiling P T (inc i n v) := by
  intro j no
  have ne : j≠i := fun y => no (y.symm ▸ pi)
  rw [inc_other ne];exact t j no

theorem Ceiling.single (t : Alone i v) (pi : P i) : Ceiling P T v := by
  intro j no
  have ne : j≠i := fun y => no (y.symm ▸ pi)
  simp [t j ne]

theorem Ceiling.cap (t : StrictTrim i U v) (pi : P i) (sub : ∀ j, U j → T j) : Ceiling P T v :=
  fun j no => t.mono sub j (fun y => no (y.symm ▸ pi))

structure Bounds (e : Grid) (f g : Sq) (W : Sites) : Prop where
  fg : f≠g
  nf : ¬W f
  ng : ¬W g
  six : size W=6
  src : ∀ i j, e i j → W i ∨ i=f ∨ i=g

theorem Bounds.flip (s : Bounds e f g W) : Bounds e g f W :=
  ⟨Ne.symm s.fg,s.ng,s.nf,s.six,fun _ _ slot => (s.src _ _ slot).imp_right Or.symm⟩

theorem Bounds.sub (s : Bounds e f g W) (link : ∀ i j, w i j → e i j) : Bounds w f g W :=
  ⟨s.fg,s.nf,s.ng,s.six,fun i j slot => s.src i j (link _ _ slot)⟩

/-- At most m missing links from each row into the six ordinary fields except x.
All loops on those fields are still present. -/
structure Dense (e : Grid) (f g : Sq) (W : Sites) (x : Sq) (m : Nat) : Prop
    extends Bounds e f g W where
  loops : ∀ i, W i → i≠x → e i i
  reach : ∀ i, W i → ∀ T : Sites, (∀ j, T j → W j) → ¬T x → size T ≤ supply e T i + m

theorem Dense.flip (s : Dense e f g W x m) : Dense e g f W x m :=
  ⟨s.toBounds.flip,s.loops,s.reach⟩

theorem Dense.restrict (s : Dense e f g W x m) (link : ∀ i j, w i j → e i j)
    (same : ∀ i j, W i → W j → e i j → w i j) : Dense w f g W x m := by
  refine ⟨s.toBounds.sub link,fun i wi ix => same _ _ wi wi (s.loops _ wi ix),?_⟩
  intro i wi T sub no
  have le : supply e T i ≤ supply w T i :=
    size_mono fun _ a => ⟨same _ _ wi (sub _ a.2) a.1,a.2⟩
  have := s.reach i wi T sub no
  omega

theorem Dense.ample (s : Dense e f g W x m)
    (sub : ∀ i, T i → W i) (nx : ¬T x) (few : size T≤4) (time : n+1+m≤size T)
    (empty : emptyRow e f) (room : ∀ i, T i → e g i) :
    Ample (n+1) e T (fun _ => False) := by
  refine ⟨by omega,?_,?_⟩
  · intro i ti
    have wi := sub _ ti
    have ix : i≠x := fun y => nx (y ▸ ti)
    have many : 4≤size (without (without W x) i) := by
      have a : size W≤size (without W x)+1 := drop_le _ _
      have b : size (without W x)≤size (without (without W x) i)+1 := drop_le _ _
      have := s.six;omega
    have ok := s.reach i wi (without (without W x) i) (fun _ z => z.1.1) (by simp [without])
    obtain ⟨j,leg,y⟩ := pick (S:=fun j => e i j ∧ without (without W x) i j)
      (by unfold supply at ok;omega)
    exact ⟨s.loops _ wi ix,j,y.2,leg⟩
  intro i
  by_cases wi : W i
  · exact .inl (by have := s.reach _ wi T sub nx;omega)
  by_cases ig : i=g
  · subst i
    exact .inl (Nat.le_trans (by omega : n+1≤size T) (size_mono fun j v => ⟨room j v,v⟩))
  right
  intro j leg
  have eq := ((s.src i j leg).resolve_left wi).resolve_right ig
  exact (empty j (eq ▸ leg)).elim


theorem Dense.finish (s : Dense e f g W x m)
    (sub : ∀ i, T i → W i) (nx : ¬T x) (few : size T≤4)
    (nol : ¬e f f) (mirror : ∀ i, e f i ↔ e i f) (ready : 0<size (e f))
    (room : ∀ i, T i → e g i) (time : n+m≤size (e f)+size T) :
    Secure n e (some f) (StrictTrim f T) := by
  have nf := s.nf
  have fg := s.fg
  by_cases enough : n≤size (e f)
  · obtain ⟨i,hi⟩ := pick ready
    have t := locked nol mirror enough
    rw [aim_open hi] at t
    exact t.mono (fun _ only => StrictTrim.only only)
  apply intercept nol mirror ready (fun v => nf (sub _ v))
  intro i fi
  have if' : i≠f := fun eq => nol (eq ▸ fi)
  have z : Dense (edge (strip e f) i f) f g W x m := by
    apply s.restrict
    · rintro j k (v|⟨rfl,rfl⟩)
      · exact v.1
      exact (mirror _).mp fi
    intro j k wj wk slot
    exact .inl ⟨slot,by grind,by grind⟩
  rw [show n-size (e f)=(n-size (e f)-1)+1 by omega]
  apply z.ample sub nx few (by omega)
  · unfold emptyRow edge strip;grind
  exact fun j tj => .inl ⟨room _ tj,Ne.symm fg,fun eq => nf (eq ▸ sub _ tj)⟩

theorem Dense.into (s : Dense e f g W x m)
    (sub : ∀ i, T i → W i) (nx : ¬T x) (few : size T≤4)
    (nol : ¬e f f) (mirror : ∀ i, e f i ↔ erase e j f i f)
    (room : ∀ i, T i → e g i) (time : n+m≤size (e f)+size T)
    (give : e j f) (jf : j≠f) :
    Defend n e (aim e j) (StrictTrim f T) := by
  intro B reply
  by_cases pos : 0<size (e f)
  · obtain ⟨a,fa⟩ := pick pos
    have s' : Dense (erase e j f) f g W x m :=
      s.restrict (fun _ _ y => y.1) (fun i k wi wk z => ⟨z,fun v => s.nf (v.2 ▸ wk)⟩)
    have same : erase e j f f = e f := by funext;unfold erase;grind
    have active := reply.next give ⟨a,fa,by grind⟩
    have newMirror : ∀ i, erase e j f f i ↔ erase e j f i f := by
      rw [same]
      exact mirror
    exact s'.finish sub nx few (by rw [same];exact nol) newMirror (by rw [same];exact pos)
      (fun i ti => ⟨room i ti,fun v => s.nf (v.2 ▸ sub i ti)⟩) (by rw [same];exact time) _ active
  have empty : emptyRow e f := fun i y => pos (size_pos y)
  cases n with
  | zero => exact ⟨nilV,reply.1 rfl,by simp [StrictTrim,nilV]⟩
  | succ n =>
    have := size_zero empty
    exact (s.ample sub nx few (by omega) empty room).direct (fun t => s.nf (sub _ t)) empty reply

end Cross
end
end UT3.Kernel
