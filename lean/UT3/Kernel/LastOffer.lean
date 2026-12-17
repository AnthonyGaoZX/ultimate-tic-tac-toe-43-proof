import UT3.Kernel.Screen

/-! For the eight corner exceptions defer p until all four marks in S will be O's. X can no longer take h at that point. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Three
open Guard Late

variable {a b c d f g h i j k p q r t x y z : Sq} {m n l : Nat} {Z U W S T R V L : Sites}
    {v : Profile} {e w : Grid} {B : Goal} {u : Board} {z' : Tile} {o : Option Sq} {turn : Bool}


open Shift Attack

def extraCases := [99,141,165,225,270,330,354,396]

def listed (m : Nat) (p h i : Sq) := (member m i && i != p) || i==h

set_option synthInstance.maxSize 2500 in
set_option maxHeartbeats 3000000 in
theorem finalSets : ∀ b h p : Sq, exception b h p=true →
    (¬through 4 b h) ∧ (∀ i, ¬through b h i) ∧
    ∃ m∈extraCases, member m b=false ∧ member m 4=false ∧ member m h=false ∧
      member m p=true ∧ countCode m=4 ∧ aligns (member m)=false ∧
      aligns (listed m p h)=false ∧ aligns (fun i => !member m i)=false := by
  unfold through touches
  decide +kernel

theorem trimSet (r : Sq → Bool) (a : aligns r=false) : noLine (fun i => r i=true) := by
  intro l hl hit
  obtain ⟨x,y,z⟩ := (touch_three _).mp hit
  have : aligns r=true := List.any_eq_true.mpr ⟨l,hl,by simp [x,y,z]⟩
  unfold aligns at a this
  grind

theorem panel (b4 : b≠4) (oh : others 4 b h) (ex : exception b h p=true) :
    ¬through 4 b h ∧ (∀ i, ¬through b h i) ∧ ∃ S, Shutter h b (ordinary b h) S p := by
  obtain ⟨no,far,m,_,mb,m4,mh,mp,c,atS,w,z⟩ := finalSets _ _ _ ex
  let S : Sites := fun i => member m i=true
  have card : size S=4 := by
    have eq (j) : bit (member m j = true) = if member m j then 1 else 0 := by
      cases member m j <;> simp
    simp only [size,S,eq]
    exact c
  have layout : Layout h b (ordinary b h) S := by
    refine ⟨?_,Ne.symm oh.2,by simp [ordinary,outer,others],by simp [ordinary,outer],
      num_outer ⟨Ne.symm b4,Ne.symm oh.1,Ne.symm oh.2⟩,card⟩
    intro i si
    unfold S at si
    unfold ordinary outer others;grind
  refine ⟨no,far,S,⟨layout,mp,(trimSet _ w).sub ?_,trimSet _ atS⟩,(trimSet _ z).sub ?_⟩
  · intro i hi
    simpa [listed,plus,without,S] using hi
  intro i hi
  simpa [S] using hi

theorem Shutter.use (g : Shutter h b W S p) (sub : ∀ i, U i → W i) (gone : ¬U p)
    (spread : ∀ i, W i → ¬S i → U i)
    (net : grid u=fans h b W U W) (act : u.active=aim (grid u) h)
    (flat : ¬through 4 b h) (marks : Marks u b h)
    (one : ∀ i, 1 ≤ charge u i) (two : ∀ i, i=b ∨ U i → 2 ≤ charge u i) :
    ¬Force (2*(5+size U)) false u := by
  have s : Screen h b W W S U W p :=
    ⟨Fresh.whole ⟨g.toLayout,sub,fun _ v => v⟩ (fun _ r => ⟨spread _ r.1 r.2,r.1⟩),gone,g.sub _ g.sp⟩
  have monitor : Monitor u h b W W S p := by
    refine ⟨g.toSequence4,g.nb,fun i _ => one i,?_,?_,?_⟩
    · rintro i ns (wi|eq)
      · exact .inl (two _ (.inr (spread i wi ns)))
      exact .inl (two _ (.inl eq))
    · intro i si empty
      rw [net] at empty
      exact (empty (.inr (.inl ⟨rfl,g.sub _ si⟩))).elim
    right
    intro l hl
    apply Classical.byContradiction
    intro bad
    exact g.cut l hl (by grind)
  exact s.guard ⟨monitor,.inl ⟨noLine.three flat,marks,one⟩⟩ (by rw [g.six];omega) net
    (act.trans (by rw [net]))

theorem Freed.blocked (t : Freed u b U) (oh : others 4 b h) (spent : ¬U h) (miss : ¬U p)
    (ex : exception b h p=true) (hot : ∀ i, ordinary b h i → ¬U i → i=p)
    (x : (h,h)∈u.moves) : ¬Force (2*(5+size U)) false (u.play true (h,h)) := by
  obtain ⟨flat,_,S,g⟩ := panel (Ne.symm t.ne) oh ex
  have sub : ∀ i, U i → ordinary b h i := fun i ui =>
    ⟨t.sub _ ui,fun eq => spent (eq ▸ ui)⟩
  have spread (i : Sq) (wi : ordinary b h i) (ns : ¬S i) : U i :=
    Classical.byContradiction (fun v => ns ((hot _ wi v).symm ▸ g.sp))
  have dry : Dry u h b (without S p) (fun _ => False) :=
    ⟨t.toStamp.label _,noLine.three flat,t.basic,fun _ _ _ z => z.elim,.inl g.early⟩
  have step := dry.hit (T:=fun _ => False) x (.inl rfl) (.inl g.early) (fun _ _ _ z => z.elim)
  apply g.use sub miss spread _ (next_active _ _ _ _) flat step.marks step.one
  · intro i hi
    have ih : i≠h := fun e => by have := oh.2; grind
    simpa [ih] using Nat.le_trans (t.two i hi) (cost_step x true i)
  rw [grid_play x,t.slots]
  apply grid_eq
  have hb := oh.2
  unfold erase wheel fans ordinary outer;grind


theorem Returned.exceptional (t : Returned u b h U) (b4 : b≠4) (ex : exception b h p=true)
    (miss : ¬U p) (hot : ∀ i, ordinary b h i → ¬U i → i=p) :
    ¬Force (2*(5+size U)) false u := by
  obtain ⟨flat,no,S,g⟩ := panel b4 t.hb ex
  have spread (i : Sq) (wi : ordinary b h i) (ns : ¬S i) : U i :=
    Classical.byContradiction (fun v => ns ((hot _ wi v).symm ▸ g.sp))
  have two := t.still (fun i _ => no i)
  exact g.use t.sub miss spread t.slots t.act flat t.marks t.one (fun i y =>
    y.elim (fun eq => eq.symm ▸ two) (t.two i))

theorem Freed.withOne (t : Freed u b U) (op : Opposite b d) (oh : others 4 b h)
    (fresh : U h) (hp : others 4 b p) (miss : ¬U p) (hot : ∀ i, ordinary b h i → ¬U i → i=p)
    (jok : j=h ∨ j=b) (best : Best u (2*(5+size U)) (h,j)) : h=d ∧ j=b := by
  have gone : ¬without U h p := fun z => miss z.1
  by_cases valid : exception b h p=false
  · exact t.onlyReply op oh fresh hp valid gone hot jok best
  have ex : exception b h p=true := by grind
  have hot' (i : Sq) (wi : ordinary b h i) (no : ¬without U h i) : i=p :=
    hot i wi (fun v => no ⟨v,wi.2⟩)
  rcases jok with eq|eq
  · subst j
    obtain ⟨r,w⟩ := t.fresh fresh best.1 best.2
    exact (r.exceptional (Ne.symm t.ne) ex gone hot' w).elim
  subst j
  obtain ⟨s,x,win⟩ := t.relay fresh best.1 best.2
  exact (s.blocked oh (by simp [without]) gone ex hot' x win).elim

def nextFree (b d p : Sq) : Move := if p=d then (d,d) else (d,b)

theorem later (t : Reserve u b (without (others 4 b) p)) (s : Stamp u b)
    (op : Opposite b d) (op' : others 4 b p) :
    ∀ m, Best (u.play false (b,4)) 22 m ↔ m=nextFree b d p := by
  have sizeP : size (without (others 4 b) p)+1=7 := (drop_eq op').trans (num_others t.ne)
  rw [show 22=2*(5+size (without (others 4 b) p)) by omega]
  have high := t.free.2.2.2.2
  apply Late.single high t.free.2.2.2.1
  rintro ⟨h,j⟩ best
  obtain ⟨oh,opts⟩ := t.options (by omega) best
  have g := freed t s
  by_cases equal : h=p
  · subst h
    have gone : ¬without (others 4 b) p p := by simp [without]
    have jp := opts.resolve_right (fun v => gone v.2)
    subst j
    by_cases pd : p=d
    · simp [nextFree,pd]
    obtain ⟨S,c,_⟩ := chance (Ne.symm t.ne) oh oh (exception_self b p) gone
      (fun i wi no => (no wi).elim)
    exact (g.spent oh gone (noLine.three (plainDiff _ _ _ ((opposites _ _).mp op).2 pd))
      c best.1 best.2).elim
  obtain ⟨hd,jb⟩ := g.withOne op oh ⟨oh,equal⟩ op' (by simp [without])
    (fun i wi ni => Classical.byContradiction (fun z => ni ⟨wi.1,z⟩))
    (opts.imp_right And.left) best
  have pd : p≠d := by grind
  simp [nextFree,pd,hd,jb]

#print axioms later


end Three
end
end UT3.Kernel
