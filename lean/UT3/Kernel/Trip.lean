import UT3.Kernel.Links

/-! Switching between the two fields when X consumes an ordinary loop. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Cross
open Guard Late Prefix Shift Attack Three

variable {a b c d f g h i j k p q r t x y z : Sq} {m n l : Nat} {Z U W S T R V L P D J K : Sites}
    {v : Profile} {e w : Grid} {B : Goal} {u : Board} {z' : Tile} {o : Option Sq} {turn : Bool}


theorem Stage.trip (s : Stage w f g a c t W S z U V m)
    (sx : S x) (time : n+m≤size U+size V) :
    Secure n (erase (weave w f g a c t U V) x x) (some f) (limited f g a S z) := by
  let e := erase (weave w f g a c t U V) x x
  have wx := s.sub x (.inl sx)
  have fg := s.bh
  have nf := s.nb
  have ng := s.nh
  have wa := s.wa
  have wc := s.wc
  have ac := s.ac
  have va : ¬V a := fun y => s.na (s.cover _ y)
  have vc : ¬V c := fun y => s.nc (s.cover _ y)
  have uc : ¬U c := fun y => vc (s.uv _ y)
  have uf : ¬U f := fun y => nf (s.side _ (s.uv _ y)).1
  have ug : ¬U g := fun y => ng (s.side _ (s.uv _ y)).1
  have vf : ¬V f := fun y => nf (s.side _ y).1
  have vg : ¬V g := fun y => ng (s.side _ y).1
  have left : e f=plus U a := by
    apply Eq.trans _ s.rows.1
    funext;unfold e erase;grind
  have right : e g=plus V c := by
    apply Eq.trans _ s.rows.2
    funext;unfold e erase;grind
  have first (i : Sq) : e i f ↔ U i ∨ i=c ∧ t=f := by
    have := (s.inputs i).1;unfold e erase;grind
  have second (i : Sq) : e i g ↔ V i ∨ i=a ∨ i=c ∧ t=g := by
    have := (s.inputs i).2;unfold e erase;grind
  have dense : Dense e f g W x m :=
    s.toLinks.close (s.bounds.sub (fun _ _ y => y.1)) (fun _ _ ix v => ⟨.inl v,by grind⟩)
  have jump : Jump e f g a := by
    refine ⟨by grind,by grind,by rw [left];exact .inr rfl,
      (second a).mpr (.inr (.inl rfl)),?_,?_,?_,?_⟩
    · rw [left];unfold plus;grind
    · rw [right];unfold plus;grind
    · rw [left];unfold plus;grind
    intro i ne slot
    rw [left] at slot
    exact (first i).mpr (.inl (slot.resolve_right ne))
  rcases s.tip with tg|tf
  · have last (i : Sq) : e g i ↔ e i g ∧ i≠a := by
      rw [right,second];unfold plus;grind
    have val : size (e g)=size V+1 := by rw [right];exact insert_eq vc
    have drop : size U≤size (without U x)+1 := drop_le _ _
    have cU : ∀ i, without U x i → plus S z i := fun _ y => s.cover _ (s.uv _ y.1)
    apply (dense.pathway jump last (T:=without U x) (fun _ y => s.sub _ (cU _ y))
      (by simp [without]) (fun y => s.na (cU _ y)) (Nat.le_trans (size_mono cU) (Nat.le_of_eq s.four))
      (by rw [left];exact fun _ y => .inl y.1) (n:=n) (by omega)).mono
    exact fun _ cap => .inl (cap.widen (fun _ a => .inr a) cU)
  have back : Jump e g f c := by
    refine ⟨by grind,by grind,by rw [right];exact .inr rfl,(first c).mpr (.inr ⟨rfl,tf⟩),
      jump.right,jump.left,?_,?_⟩
    · rw [right];unfold plus;grind
    intro i ne slot
    rw [right] at slot
    exact (second i).mpr (.inl (slot.resolve_right ne))
  have last (i : Sq) : e f i ↔ i=a ∨ (e i f ∧ i≠c) := by
    rw [left,first];unfold plus;grind
  have ua : ¬U a := fun y => va (s.uv _ y)
  have val : size (e f)=size U+1 := by rw [left];exact insert_eq ua
  have drop : size V≤size (without V x)+1 := drop_le _ _
  have cV : ∀ i, without V x i → plus S z i := fun _ y => s.cover _ y.1
  apply (dense.cycle jump back ac (by rw [right];unfold plus;grind) (by rw [first];grind) last
    (T:=without V x) (fun _ y => s.sub _ (cV _ y)) (by simp [without]) (fun y => s.nc (cV _ y))
    (Nat.le_trans (size_mono cV) (Nat.le_of_eq s.four)) (by rw [right];exact fun _ y => .inl y.1)
    (n:=n) (by omega)).mono
  exact fun _ cap => .inl (cap.widen (fun _ a => .inr a) cV)

#print axioms Stage.trip


theorem Stage.last (s : Stage w f g a c t W S z U V m)
    (out : ∀ i, U i → ¬S i) (time : n+m≤size U+size V) :
    Defend n (weave w f g a c t U V) (aim (weave w f g a c t U V) f)
      (limited f g a S z) := by
  intro B reply
  cases n with
  | zero => exact ⟨_,reply.1 rfl,.none⟩
  | succ n =>
    let F := weave w f g a c t U V
    let e := erase F f a
    have fg := s.bh
    have nf := s.nb
    have ng := s.nh
    have wa := s.wa
    have af : a≠f := by grind
    have ac := s.ac
    have fa : F f a := by rw [show F f=plus U a from s.rows.1];exact .inr rfl
    have play := reply.next fa ⟨a,.inl (s.loops a wa),by grind⟩
    have low : size U≤1 := by
      have one (i : Sq) (ui : U i) : i=z := (s.cover _ (s.uv _ ui)).resolve_left (out _ ui)
      exact small_iff.mpr (fun i j a b => (one _ a).trans (one _ b).symm)
    have sub : ∀ i, V i → W i := fun _ vi => (s.side _ vi).1
    have reach (i : Sq) (wi : W i) (T : Sites) (ok : ∀ j, T j → W j) :
        size T ≤ supply e T i + m := by
      have link : supply w T i ≤ supply e T i :=
        size_mono (fun _ z => ⟨⟨.inl z.1,by grind⟩,z.2⟩)
      have := s.reach i wi T ok;omega
    have free (i : Sq) (vi : plus W g i) : n ≤ supply e V i := by
      rcases vi with wi|ig
      · have := reach i wi V sub;omega
      subst i
      apply Nat.le_trans (show n≤size V by omega)
      exact size_mono (fun _ v => ⟨⟨.inr (.inr (.inr (.inl ⟨rfl,v⟩))),by grind⟩,v⟩)
    have big (i : Sq) (vi : V i) : n+1 ≤ supply e (fun _ => True) i := by
      have six := reach i (sub _ vi) W (fun _ y => y)
      have all : supply e W i ≤ supply e (fun _ => True) i := size_mono fun _ y => ⟨y.1,trivial⟩
      have := s.six
      have := s.limits.2
      omega
    have safe (i : Sq) (hi : without V z i) := (s.cover _ hi.1).resolve_right hi.2
    have no (i j : Sq) (wi : W i) (ui : ¬U i) (ic : i≠c) (slot : e i j) : plus W g j := by
      have jf : j≠f := by
        intro eq
        subst j
        exact ((s.inputs i).1.mp slot.1).elim ui (fun y => ic y.1)
      exact (s.tail _ _ wi slot.1).imp_right (fun y => y.resolve_left jf)
    have rows (i j : Sq) (hi : without V z i) : e i j → plus W g j :=
      no i j (sub _ hi.1) (fun y => out i y (safe _ hi)) (s.side i hi.1).2.2.1
    have na : ¬V a := fun y => s.na (s.cover _ y)
    obtain ⟨v,hv,limit⟩ := cutoff na free big safe rows
      (fun j => no a j wa (fun u => na (s.uv _ u)) ac) B play
    exact ⟨_,hv,.inr (limit.widen (fun _ y => y) s.cover)⟩

#print axioms Stage.last

end Cross
end
end UT3.Kernel
