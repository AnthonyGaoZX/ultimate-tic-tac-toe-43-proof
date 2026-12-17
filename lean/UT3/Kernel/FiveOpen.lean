import UT3.Kernel.UsePlans

/-! With five ordinary exits, every free choice other than the prescribed response loses time. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Three
open Guard Late

variable {a b c d f g h i j k p q r t x y z : Sq} {m n l : Nat} {Z U W S T R V L : Sites}
    {v : Profile} {e w : Grid} {B : Goal} {u : Board} {z' : Tile} {o : Option Sq} {turn : Bool}


open Prefix Shift Attack

theorem gapCount (sub : ∀ i, U i → W i) :
    size U + size (rest2 W U)=size W := by
  have eq : size (fun i => W i ∧ U i) = size U := size_eq (by grind)
  rw [← eq]
  exact partition W U

theorem oneMissing (sub : ∀ i, U i → W i) (count : size W=size U+1) :
    ∃ p, W p ∧ ¬U p ∧ ∀ i, W i → ¬U i → i=p := by
  have card := gapCount sub
  obtain ⟨p,hp⟩ := pick (S:=rest2 W U) (by omega)
  exact ⟨p,hp.1,hp.2,fun i wi ni =>
    (small_iff (S:=rest2 W U)).mp (by omega) i p ⟨wi,ni⟩ hp⟩

theorem twoMissing (sub : ∀ i, U i → W i) (count : size W=size U+2) :
    ∃ x y, W x ∧ W y ∧ x<y ∧ ∀ i, W i → (¬U i ↔ pair x y i) := by
  have card := gapCount sub
  obtain ⟨p,wp,up⟩ := pick (S:=rest2 W U) (by omega)
  have sub' : ∀ i, U i → without W p i := fun _ z => ⟨sub _ z,fun e => up (e ▸ z)⟩
  have drop : size (without W p)+1=size W := drop_eq wp
  obtain ⟨q,⟨wq,qp⟩,uq,only⟩ := oneMissing sub' (by omega)
  unfold without at only
  by_cases lt : p<q
  · exact ⟨p,q,wp,wq,lt,by unfold pair;grind⟩
  exact ⟨q,p,wq,wp,by change q≠p at qp;exact (Fin.lt_or_lt_of_ne qp).resolve_right lt,by unfold pair;grind⟩

theorem Returned.four (t : Returned u b h U) (op : Opposite b d) (num : size U=4) :
    ¬Force (2*(5+size U)) false u := by
  have b4 := Ne.symm op.1.1
  have six : size (ordinary b h)=6 :=
    num_outer ⟨op.1.1,Ne.symm t.hb.1,Ne.symm t.hb.2⟩
  obtain ⟨x,y,wx,wy,lt,hot⟩ := twoMissing t.sub (by omega)
  have miss : Missing b h x y y U := by unfold Missing trio;unfold pair at hot;grind
  exact t.perform op (by omega) miss (checkTwo b b4 h t.hb x wx y wy lt)

theorem Freed.spentOne (t : Freed u b U) (oh : others 4 b h) (op : Opposite b d) (hd : h≠d)
    (gone : ¬U h) (num : size U=5) (x : (h,h)∈u.moves) :
    ¬Force (2*(5+size U)) false (u.play true (h,h)) := by
  have sub : ∀ i, U i → ordinary b h i := fun i ui => ⟨t.sub i ui,fun e => gone (e ▸ ui)⟩
  have six : size (ordinary b h)=6 := num_outer ⟨op.1.1,Ne.symm oh.1,Ne.symm oh.2⟩
  obtain ⟨p,wp,miss,hot⟩ := oneMissing sub (by omega)
  by_cases ex : exception b h p=false
  · obtain ⟨S,g,_⟩ := chance (Ne.symm op.1.1) oh wp.1 ex miss hot
    exact t.spent oh gone (noLine.three (plainDiff _ _ _ ((opposites b d).mp op).2 hd)) g x
  exact t.blocked oh gone miss (by grind) hot x

theorem freeFive (t : Reserve u b U) (s : Stamp u b) (op : Opposite b d) (num : size U=5) :
    ∀ m, Best (u.play false (b,4)) (2*(5+size U)) m ↔ m=(if U d then (d,b) else (d,d)) := by
  have g := freed t s
  apply Late.single t.free.2.2.2.2 t.free.2.2.2.1
  rintro ⟨h,j⟩ best
  obtain ⟨oh,opts⟩ := t.options (by omega) best
  rcases opts with jh|⟨jb,uh⟩
  · subst j
    by_cases uh : U h
    · obtain ⟨ret,w⟩ := g.fresh uh best.1 best.2
      have drop : size (without U h)+1=size U := drop_eq uh
      exact (ret.four op (by omega) w).elim
    by_cases hd : h=d
    · subst h;simp [uh]
    exact (g.spentOne oh op hd uh num best.1 best.2).elim
  subst j
  by_cases hd : h=d
  · subst h;simp [uh]
  exact (g.forbidB uh (by omega)
    (noLine.three (plainDiff _ _ _ ((opposites b d).mp op).2 hd)) best.1 best.2).elim

theorem Frame.freeLast (s : Frame u b d U) (six : size U=6) : FreeOK u b d U := by
  intro ff
  have g := s.unopened ff
  have count : size (without U 4)+1=6 := (drop_eq ff).trans six
  have result := freeFive g.1 g.2 s.op (by omega)
  have d4 := Ne.symm s.op.1.2.1
  rw [show 4+size U=5+size (without U 4) by omega]
  simpa [rule,without,d4] using result

#print axioms Frame.freeLast

end Three
end
end UT3.Kernel
