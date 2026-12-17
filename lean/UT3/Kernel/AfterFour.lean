import UT3.Kernel.Exchange

/-! Signs of the marks still matter after the centre is filled. We carry them along all histories before b4. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Three
open Guard Late

variable {a b c d f g h i j k p q r t x y z : Sq} {m n l : Nat} {Z U W S T R V L : Sites}
    {v : Profile} {e w : Grid} {B : Goal} {u : Board} {z' : Tile} {o : Option Sq} {turn : Bool}


open Prefix Shift Attack

variable {path ys : List Sq}

theorem untouched (u : Board) (turn : Bool) (ne : i≠j) (k : Sq) :
    (u.play turn (j,k)).atF i = u.atF i := by
  have diff : j.val ≠ i.val := fun eq => ne (Fin.ext eq.symm)
  simp [Board.play,Board.atF,Vector.getElem_set_ne,diff]

structure Stamp (u : Board) (b : Sq) : Prop where
  full : owner (u.atF 4)=2
  marks : ∀ i j, digit (u.atF i) j=1 → pair 4 b j
  single : ∀ j, digit (u.atF b) j=1 → j=b

theorem Stamp.label (s : Stamp u b) (h : Sq) : Marks u b h := by
  intro i j x
  have := s.marks i j x
  unfold pair at this
  unfold trio;grind

theorem Stamp.begin (nd : path.Nodup) (nc : 4∉path) (len : path.length=7)
    (b4 : b≠4) (fresh : b∉path) : Stamp (at17 path b) b := by
  obtain ⟨fr,num⟩ := path_standard nd nc
  obtain ⟨leg,s,_,x⟩ := playO fr b4 (show ¬used path b from fresh)
  have all (j : Sq) (j4 : j≠4) : digit (((centre path).play false (4,b)).atF 4) j=2 := by
    apply s.marks j
    by_cases jb : j=b
    · exact .inr jb
    exact .inl ((all_seven (show ¬used path 4 from nc) b4 (show ¬used path b from fresh)
      (num.trans len) j).mpr ⟨j4,jb⟩)
  have last := initial nd nc len b4 fresh
  have blank (i j : Sq) (i4 : i≠4) (j4 : j≠4) (jb : j≠b) :
      digit ((at17 path b).atF i) j=0 := by
    apply (grid_iff _ _ _).mp
    rw [last.slots]
    unfold circle wheel edge others;grind
  have high : owner (((centre path).play false (4,b)).atF 4)=2 := by
    have z := (fr.frame.gap 4).1
    have no : owner ((centre path).atF 4)≠1 := by
      intro yes
      unfold charge at z
      rw [owner_zero yes] at z;omega
    have rel : Reliable (((centre path).play false (4,b)).atF 4) := by
      have new : ((centre path).play false (4,b)).atF 4 =
          put ((centre path).atF 4) false b := by simp [Board.atF,Board.play]
      rw [new]
      exact Reliable.send (legal_parts leg).2 no
    apply rel.good
    exact List.any_eq_true.mpr ⟨(0,1,2),by simp [lines],by
      simp [all 0 (by decide),all 1 (by decide),all 2 (by decide)]⟩
  have same : (at17 path b).atF 4 = ((centre path).play false (4,b)).atF 4 :=
    untouched _ true (Ne.symm b4) _
  refine ⟨by rw [same];exact high,?_,?_⟩
  · intro i j one
    by_cases j4 : j=4
    · exact .inl j4
    right
    by_cases i4 : i=4
    · subst i;rw [same,all _ j4] at one;contradiction
    exact Classical.byContradiction (fun jb => by rw [blank _ _ i4 j4 jb] at one;contradiction)
  intro j one
  apply Classical.byContradiction
  intro jb
  have slot : grid (at17 path b) b j := by rw [last.slots];unfold circle edge wheel others;grind
  rw [(grid_iff _ _ _).mp slot] at one;contradiction

theorem Stamp.send (s : Stamp u b) (leg : (b,i)∈u.moves) (b4 : b≠4) :
    Stamp (u.play false (b,i)) b := by
  refine ⟨by rw [untouched _ _ (Ne.symm b4)];exact s.full,?_,?_⟩
  · intro k j x
    rw [cells_after leg] at x
    apply s.marks k j
    simp [color] at x;grind
  intro j x
  rw [cells_after leg] at x
  apply s.single
  simp [color] at x;grind

theorem Stamp.back (s : Stamp u b) (leg : (i,b)∈u.moves) (i4 : i≠4) (ib : i≠b) :
    Stamp (u.play true (i,b)) b := by
  refine ⟨by rw [untouched _ _ (Ne.symm i4)];exact s.full,?_,?_⟩
  · intro k j x
    rw [cells_after leg] at x
    split at x
    · exact .inr (by grind)
    exact s.marks _ _ x
  rw [untouched _ _ (Ne.symm ib)]
  exact s.single

theorem Stamp.ordered (nd : path.Nodup) (nc : 4∉path) (len : path.length=7)
    (b4 : b≠4) (fresh : b∉path) (ys : List Sq) (ok : ys.Nodup) (ne : 4∉ys) (nb : b∉ys) :
    Stamp (Late.after path b ys) b := by
  induction ys with
  | nil => exact Stamp.begin nd nc len b4 fresh
  | cons i ys ih =>
    obtain ⟨ni,distinct⟩ := List.nodup_cons.mp ok
    simp only [List.mem_cons,not_or] at ne nb
    have last := ih distinct ne.2 nb.2
    have live := (progress (initial nd nc len b4 fresh) distinct ne.2 nb.2).1
    have hi : left b ys i := ⟨⟨Ne.symm ne.1,Ne.symm nb.1⟩,ni⟩
    exact (last.send (live.out hi).1 b4).back ((live.reply hi _).mpr rfl).1
      (Ne.symm ne.1) (Ne.symm nb.1)


theorem Reliable.stayO (t : Reliable (u.atF i)) (leg : (i,j)∈u.moves) :
    Reliable ((u.play true (i,j)).atF i) := by
  constructor
  intro win
  have prev : OLine (u.atF i) := by
    obtain ⟨z,hz,c⟩ := List.any_eq_true.mp win
    refine List.any_eq_true.mpr ⟨z,hz,?_⟩
    simp [cells_after leg,color] at c ⊢
    grind
  have same : (u.play true (i,j)).atF i = put (u.atF i) true j := by
    simp [Board.atF,Board.play]
  rw [same,(put_spec _ true _ (legal_parts leg).2).2]
  simp [updatedOwner,t.good prev]

structure Freed (u : Board) (b : Sq) (U : Sites) : Prop extends Stamp u b where
  ne : (4 : Sq)≠b
  sub : ∀ i, U i → others 4 b i
  slots : grid u = wheel 4 b U
  basic : ∀ i, 1 ≤ charge u i
  two : ∀ i, i=b ∨ U i → 2 ≤ charge u i
  boss : Reliable (u.atF b)
  four : digit (u.atF b) 4=2

theorem freed (t : Reserve u b U) (s : Stamp u b) :
    Freed (u.play false (b,4)) b U := by
  obtain ⟨leg,net,_⟩ := t.free
  have bl (i : Sq) : charge u i ≤ charge (u.play false (b,4)) i := by
    simpa using cost_step leg false i
  have no : owner (u.atF b)≠1 := by
    intro yes
    have q := t.basic b
    unfold charge at q
    rw [owner_zero yes] at q;omega
  have same : (u.play false (b,4)).atF b = put (u.atF b) false 4 := by
    simp [Board.atF,Board.play]
  exact ⟨s.send leg (Ne.symm t.ne),t.ne,t.sub,net,fun i => Nat.le_trans (t.basic i) (bl i),
    fun i hi => Nat.le_trans (t.two i hi) (bl i),by rw [same];exact Reliable.send (legal_parts leg).2 no,
    by simp [cells_after leg,color]⟩

theorem Freed.reply (t : Freed u b U) (uh : U h)
    (x : (h,b)∈u.moves) (y : (b,h)∈(u.play true (h,b)).moves) :
    Freed ((u.play true (h,b)).play false (b,h)) b (without U h) := by
  have h4 := (t.sub _ uh).1
  have hb := (t.sub _ uh).2
  have step (i : Sq) :
      charge u i ≤ charge ((u.play true (h,b)).play false (b,h)) i + (if i=h then 1 else 0) := by
    have a := cost_step x true i
    have c := cost_step y false i
    simp at a c;omega
  have one (i : Sq) : 1 ≤ charge (u.play true (h,b)) i := by
    have a := cost_step x true i
    by_cases ih : i=h
    · subst i;have := t.two _ (.inr uh);simp at a;omega
    have := t.basic i;simp [ih] at a;omega
  refine ⟨(t.toStamp.back x h4 hb).send y (Ne.symm t.ne),t.ne,fun _ v => t.sub _ v.1,
    ?_,?_,?_,?_,?_⟩
  · rw [grid_play y,grid_play x,t.slots]
    apply grid_eq
    have := t.ne
    unfold erase wheel others without;grind
  · intro i;exact Nat.le_trans (one _) (by simpa using cost_step y false i)
  · intro i mem
    have ih : i≠h := by unfold without at mem;grind
    have a := step i
    have c := t.two i (by unfold without at mem;grind)
    simp [ih] at a;omega
  · have r : Reliable ((u.play true (h,b)).atF b) := by
      rw [untouched _ true (Ne.symm hb)]
      exact t.boss
    exact r.step (one _) y (by simp)
  simp [cells_after y,cells_after x,Ne.symm hb,t.four,Ne.symm h4]


end Three
end
end UT3.Kernel
