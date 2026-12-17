import UT3.Kernel.Trip

/-! Process three paired fields from f before taking fa. If X goes to g, O immediately returns. Ordinary detours pay for their lost pair. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Cross
open Guard Late Prefix Shift Attack Three

variable {a b c d f g h i j k p q r t x y z : Sq} {m n l : Nat} {Z U W S T R V L P D J K : Sites}
    {v : Profile} {e w : Grid} {B : Goal} {u : Board} {z' : Tile} {o : Option Sq} {turn : Bool}


theorem Stage.pick (s : Stage w f g a c t W S z U V m) (time : n+m ≤ size U + size V)
    (push : ∀ x, S x → U x → Stage w f g a c t W S z (without U x) V m →
      n+m≤size (without U x)+size V+1 →
      Secure n (edge (weave w f g a c t (without U x) V) x f) (some x) (limited f g a S z)) :
    Defend n (weave w f g a c t U V) (aim (weave w f g a c t U V) f)
      (limited f g a S z) := by
  by_cases openS : ∃ x, S x ∧ U x
  · obtain ⟨x,sx,ux⟩ := openS
    have wx := s.sub x (.inl sx)
    have nf := s.nb
    have ng := s.nh
    have fg := s.bh
    have na := s.na
    have nc := s.nc
    have wa := s.wa
    have wc := s.wc
    have xa : x≠a := fun y => na (.inl (y ▸ sx))
    have fx : weave w f g a c t U V f x := by rw [s.rows.1];exact .inl ux
    have wf : ¬w f x := fun v => nf (s.src _ _ v)
    have rule : erase (weave w f g a c t U V) f x =
        edge (weave w f g a c t (without U x) V) x f := by
      apply grid_eq;unfold edge weave erase without;grind
    have new : Stage w f g a c t W S z (without U x) V m := by
      have nz := s.nz
      exact ⟨s.toShape,s.toLinks,fun _ z => s.uv _ z.1,s.cover,s.uz,by grind⟩
    intro B reply
    have nxt := reply.next fx ⟨x,.inl (s.loops _ wx),by grind⟩
    rw [rule] at nxt
    have drop : size (without U x)+1=size U := drop_eq ux
    exact push x sx ux new (by omega) _ nxt
  exact s.last (by grind) time


set_option maxHeartbeats 520000 in
theorem Stage.stay (s : Stage w f g a c t W S z U V m) (sx : S x) (ux : ¬U x)
    (time : n+m ≤ size U+size V+1) :
    Secure n (edge (weave w f g a c t U V) x f) (some x) (limited f g a S z) := by
  induction n generalizing w x U V m with
  | zero => exact fun _ play => ⟨_,play,.none⟩
  | succ n ih =>
    intro B play
    rcases play.at with stop|⟨j,slot,reply⟩
    · exact ⟨_,stop,.none⟩
    let A := weave w f g a c t U V
    let E := edge A x f
    have wx := s.sub _ (.inl sx)
    have nf := s.nb
    have ng := s.nh
    have fg := s.bh
    have xa : x≠a := fun y => s.na (.inl (y ▸ sx))
    have xc : x≠c := fun y => s.nc (.inl (y ▸ sx))
    have xf : x≠f := fun y => nf (y ▸ wx)
    have xg : x≠g := fun y => ng (y ▸ wx)
    have wf : ¬w f x := fun v => nf (s.src _ _ v)
    have wf' : ¬w x f := fun v => wf ((s.sym _ _).mp v)
    have wg : ¬w g x := fun v => ng (s.src _ _ v)
    have wg' : ¬w x g := fun v => wg ((s.sym _ _).mp v)
    have tip := s.tip
    by_cases jf : j=f
    · subst j
      have clear : ¬A x f := fun y => by
        have := (s.inputs _).1.mp y;grind
      have eq : erase (edge (weave w f g a c t U V) x f) x f=A := remove_edge clear
      rw [eq] at reply
      obtain ⟨v,hv,cap⟩ := s.pick (n:=n) (by omega)
        (fun _ si _ new tm => ih new si (by simp [without]) tm) _ reply
      exact ⟨_,hv,cap.step sx⟩
    by_cases jg : j=g
    · subst j
      have vx : V x := by
        have := (s.inputs x).2.mp (slot.resolve_right (by grind))
        grind
      have back : erase E x g g x := by
        have out : A g x := by rw [show A g=plus V c from s.rows.2];exact .inl vx
        exact ⟨.inl out,by grind⟩
      have nxt := reply.next back ⟨f,⟨.inr ⟨rfl,rfl⟩,by grind⟩,by grind⟩
      have eq : both (edge (weave w f g a c t U V) x f) x g =
          edge (weave w f g a c t U (without V x)) x f := by
        apply grid_eq
        unfold both edge weave erase without;grind
      rw [show erase (erase (edge (weave w f g a c t U V) x f) x g) g x=_ from eq] at nxt
      have new : Stage w f g a c t W S z U (without V x) m :=
        ⟨s.toShape,s.toLinks,fun i y => ⟨s.uv i y,fun eq => ux (eq ▸ y)⟩,fun i a => s.cover i a.1,s.uz⟩
      have drop : size (without V x)+1=size V := drop_eq vx
      obtain ⟨v,hv,cap⟩ := ih new sx ux (by omega) _ nxt
      exact ⟨_,hv,cap.step sx⟩
    have xj : w x j := by unfold edge weave at slot;grind
    have wj := s.src j x ((s.sym _ _).mp xj)
    by_cases eq : j=x
    · subst j
      have back : erase E x x x f := ⟨.inr ⟨rfl,rfl⟩,by grind⟩
      have fa : A f a := by rw [show A f=plus U a from s.rows.1];exact .inr rfl
      have nxt := reply.next back ⟨a,⟨.inl fa,by grind⟩,by grind⟩
      have clear : ¬A x f := fun y => by
        have := (s.inputs _).1.mp y;grind
      have new : erase (erase (edge (weave w f g a c t U V) x f) x x) x f =
          erase A x x := by
        change erase (erase (edge A x f) x x) x f=_
        apply grid_eq;unfold erase edge;grind
      rw [new] at nxt
      obtain ⟨v,hv,cap⟩ := s.trip sx (n:=n) (by omega) _ nxt
      exact ⟨_,hv,cap.step sx⟩
    have back : erase E x j j x := ⟨.inl (.inl ((s.sym _ _).mp xj)),by grind⟩
    have nxt := reply.next back ⟨f,⟨.inr ⟨rfl,rfl⟩,by grind⟩,by grind⟩
    have rule : erase (erase (edge (weave w f g a c t U V) x f) x j) j x =
        edge (weave (both w x j) f g a c t U V) x f := by
      apply grid_eq;unfold edge both erase weave;grind
    rw [rule] at nxt
    have new : Stage (both w x j) f g a c t W S z U V (m+1) :=
      ⟨s.toShape,s.toLinks.take (Ne.symm eq),s.uv,s.cover,s.uz⟩
    obtain ⟨v,hv,cap⟩ := ih new sx ux (by omega) _ nxt
    exact ⟨_,hv,cap.step sx⟩

theorem Stage.three (s : Stage w f g a c t W S z U V m)
    (time : n+m≤size U+size V) :
    Defend n (weave w f g a c t U V) (aim (weave w f g a c t U V) f)
      (limited f g a S z) :=
  s.pick time (fun _ sx _ new tm => new.stay sx (by simp [without]) tm)

#print axioms Stage.three

end Cross
end
end UT3.Kernel
