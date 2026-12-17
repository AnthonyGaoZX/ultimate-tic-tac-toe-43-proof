import UT3.Kernel.Plans

/-! Any checked choice of a four-element set gives a defense in the actual game. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Three
open Guard Late

variable {a b c d f g h i j k p q r t x y z : Sq} {m n l : Nat} {Z U W S T R V L : Sites}
    {v : Profile} {e w : Grid} {B : Goal} {u : Board} {z' : Tile} {o : Option Sq} {turn : Bool}


open Shift Attack Prefix

theorem closeGap (oh : others 4 b h) (b4 : b≠4) (wk : k=b ∨ ordinary b h k)
    (no : aligns (gaps m b k)=false) :
    Covered h (without (ordinary b h) k) (routeMask m) := by
  apply (trimSet _ no).sub
  intro i hi
  simp only [gaps,Bool.not_eq_true',Bool.or_eq_false_iff,beq_eq_false_iff_ne]
  unfold routeMask without ordinary outer others at *
  grind

theorem Carried.rest (t : Carried u b h U (without (ordinary b h) k))
    (lk : k=b ∨ ordinary b h k) (layout : Layout h b (ordinary b h) (routeMask m))
    (mk : member m k=false) (miss : Missing b h x y z U)
    (off : ∀ i, ordinary b h i → i≠k → member m i=false → ¬trio x y z i)
    (nl : aligns (member m)=false) (last : LastCheck b h x y z p k m)
    (paint : ∀ i, i=b ∨ i=k → digit (u.atF h) i=2)
    (diff : b.val+h.val≠8) (ex : ¬(p=h ∧ k=b))
    (time : n+1 ≤ size (without (ordinary b h) k)+size U) : ¬Force (2*n) false u := by
  have len : 5 ≤ size (without (ordinary b h) k) := by
    rcases lk with eq|ord
    · have eqv : without (ordinary b h) k=ordinary b h := by
        funext i;unfold without ordinary Kernel.outer others;grind
      rw [eqv,layout.six];decide
    have : size (without (ordinary b h) k)+1=6 := (drop_eq ord).trans layout.six
    omega
  have g : Panel b h U (without (ordinary b h) k) (routeMask m) := by
    refine ⟨layout,?_,?_⟩
    · intro i mi
      exact ⟨layout.sub _ mi,by unfold routeMask at mi;grind⟩
    rintro i ⟨wi,ik⟩ no
    exact Classical.byContradiction (fun ni =>
      off i wi ik (by unfold routeMask at no;grind) ((miss _ wi).mp ni))
  obtain ⟨_,wall,stay⟩ := last.2.2 diff
  have ok : SecureB u b (routeMask m) := by
    rcases stay.resolve_left ex with safe|no
    · exact .inl (extend_no safe)
    right
    apply t.stay
    intro i ui
    exact no i (t.sub _ ui).1 (fun a => (miss _ (t.sub _ ui).1).mpr a ui)
  by_cases ph : p=h
  · exact t.limit g ok (extend_no (last.1.1 ph)) len time
  obtain ⟨tp,sp,early⟩ := last.1.2 ph
  have gone := (miss p (layout.sub _ sp)).mpr tp
  have cover := closeGap t.oh t.b4 lk (wall.resolve_left ph)
  have stop : Wall u h (routeMask m) := by
    right
    intro l hl
    apply Classical.byContradiction
    intro bad
    apply cover l hl
    intro i hi
    have := paint i
    unfold without ordinary Kernel.outer others
    grind
  apply t.delay g ok sp gone (trimSet _ nl) _ stop len time
  exact (trimSet _ early).sub (fun _ z => by simpa [routeMask,listed,plus,without] using z)


theorem Returned.perform (t : Returned u b h U) (op : Opposite b d)
    (small : size U≤4) (miss : Missing b h x y z U)
    {s : Nat × Sq × Sq} (checked : Test b h x y z s) :
    ¬Force (2*(5+size U)) false u := by
  obtain ⟨m,p,k⟩ := s
  obtain ⟨mb,mh,m4,mk,num,nl,off,last⟩ := checked
  have b4 := Ne.symm op.1.1
  have sum := ((opposites b d).mp op).2
  have g : Layout h b (ordinary b h) (routeMask m) := square4 b4 t.hb mb mh m4 num
  have spread (kb : k=b) (i : Sq) (wi : ordinary b h i) (no : ¬routeMask m i) : U i := by
    apply Classical.byContradiction
    intro ni
    exact off i wi (kb.symm ▸ wi.1.2) (by unfold routeMask at no;grind) ((miss _ wi).mp ni)
  by_cases eq : b.val+h.val=8
  · obtain ⟨kb,wb,rest⟩ := last.2.1 eq
    have op' := (opposites b h).mpr ⟨b4,eq⟩
    have low := (extend_iff m 4).mp wb
    by_cases ph : p=h
    · apply t.waitOne ⟨g,extend_no (last.1.1 ph),spread kb⟩ op' _ low
      intro i wi no
      exact extend_yes (rest.1 ph i wi (by unfold routeMask at no;grind))
    obtain ⟨tp,sp,early⟩ := last.1.2 ph
    apply t.delayWin g op' ((extend_iff m b).mp (rest.2 ph)) low (spread kb) sp
      ((miss _ (g.sub _ sp)).mpr tp) (trimSet _ nl)
    exact (trimSet _ early).sub (fun _ z => by simpa [routeMask,listed,plus,without] using z)
  have flat := plainDiff b d h sum (by grind)
  have carry := t.carry b4 flat
  rcases (last.2.2 eq).1 with kb|⟨wk,tk,safe⟩
  · by_cases ph : p=h
    · exact t.light ⟨g,extend_no (last.1.1 ph),spread kb⟩ small flat
    have same : without (ordinary b h) k=ordinary b h := by
      funext i;unfold without ordinary outer others;grind
    have keep : Carried u b h U (without (ordinary b h) k) := same.symm ▸ carry
    exact keep.rest (.inl kb) g mk miss off nl last (by intro i hi;have := t.first;grind) eq (by grind) (by rw [same,g.six];omega)
  intro win
  rw [show 5+size U=(4+size U)+1 by omega] at win
  obtain ⟨next,high,paint⟩ := carry.remove wk ((miss _ wk).mpr tk) sum (safe _ sum)
    (Nat.le_refl (4+size U)) win
  have len : size (without (ordinary b h) k)+1=6 := (drop_eq wk).trans g.six
  apply next.rest (.inr wk) g mk miss off nl last _ eq (fun a => wk.1.2 a.2) (by omega) high
  intro i hi
  rw [paint]
  have := t.first
  split <;> grind

#print axioms Returned.perform

end Three
end
end UT3.Kernel
