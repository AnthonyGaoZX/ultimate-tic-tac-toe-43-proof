import UT3.Kernel.ChoiceSet

/-! Apply the four-element sets to the game, with no table of board positions. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Three
open Guard Late

variable {a b c d f g h i j k p q r t x y z : Sq} {m n l : Nat} {Z U W S T R V L : Sites}
    {v : Profile} {e w : Grid} {B : Goal} {u : Board} {z' : Tile} {o : Option Sq} {turn : Bool}


open Shift Attack

theorem extend_iff (m : Nat) (x : Sq) :
    aligns (extend m x)=true ↔ Far.lineOf (plus (fun i => member m i=true) x) := by
  constructor
  · intro ok
    obtain ⟨l,hl,c⟩ := List.any_eq_true.mp ok
    refine ⟨l,hl,(touch_three _).mpr ?_⟩
    simpa [plus,extend,and_assoc] using c
  rintro ⟨l,hl,t⟩
  exact List.any_eq_true.mpr ⟨l,hl,by simpa [plus,extend,and_assoc] using (touch_three _).mp t⟩

theorem chance (b4 : b≠4) (oh : others 4 b h) (op : others 4 b p)
    (valid : exception b h p=false) (miss : ¬ U p)
    (hot : ∀ i, ordinary b h i → ¬U i → i=p) :
    ∃ S, Selection b h U S ∧
      ((Opposite b h ∧ Far.lineOf (plus S b) ∧ Far.lineOf (plus S 4)) ∨
       (¬through 4 b h ∧ (noLine (plus S b) ∨ ∀ i, U i → ¬through b h i))) := by
  obtain ⟨m,_,mb,mh,m4,mp,num,safe,r⟩ := offer _ _ _ b4 oh op valid
  let S : Sites := fun i => member m i=true
  have card : size S=4 := by
    have eq (j) : bit (member m j = true) = if member m j then 1 else 0 := by
      cases member m j <;> simp
    simp only [size,S,eq]
    exact num
  have layout : Layout h b (ordinary b h) S := by
    refine ⟨?_,Ne.symm oh.2,by simp [ordinary,outer,others],by simp [ordinary,outer],
      num_outer ⟨Ne.symm b4,Ne.symm oh.1,Ne.symm oh.2⟩,card⟩
    intro i si
    unfold S at si
    unfold ordinary outer others;grind
  have no (x : Sq) (z : aligns (extend m x)=false) : noLine (plus S x) := by
    intro l hl hit
    have := (extend_iff m x).mpr ⟨l,hl,hit⟩
    grind
  refine ⟨S,⟨layout,no h safe,?_⟩,?_⟩
  · intro i wi ns
    apply Classical.byContradiction
    intro bad
    have eq := hot i wi bad
    have := wi.2
    unfold S at ns;grind
  rcases r with ⟨sum,y,z⟩|⟨flat,s⟩
  · exact .inl ⟨(opposites _ _).mpr ⟨b4,sum⟩,(extend_iff _ _).mp y,(extend_iff _ _).mp z⟩
  refine .inr ⟨flat,?_⟩
  rcases s with z|ex
  · exact .inl (no _ z)
  exact .inr (fun i ui col => miss ((ex i col) ▸ ui))

theorem Returned.impossible (t : Returned u b h U) (b4 : b≠4)
    (op : others 4 b p) (valid : exception b h p=false) (miss : ¬ U p)
    (hot : ∀ i, ordinary b h i → ¬U i → i=p) :
    ¬Force (2*(5+size U)) false u := by
  obtain ⟨S,g,fire|flat⟩ := chance b4 t.hb op valid miss hot
  · exact t.attack g fire.1 fire.2.1 fire.2.2
  exact t.flat g flat.1 flat.2

theorem plainDiff : ∀ b d h : Sq, b.val+d.val=8 → h≠d → ¬through 4 b h := by
  unfold through touches
  decide +kernel

theorem Freed.onlyReply (t : Freed u b U) (op : Opposite b d) (oh : others 4 b h)
    (fresh : U h) (hp : others 4 b p) (valid : exception b h p=false)
    (miss : ¬without U h p) (hot : ∀ i, ordinary b h i → ¬U i → i=p)
    (jok : j=h ∨ j=b) (best : Best u (2*(5+size U)) (h,j)) : h=d ∧ j=b := by
  have exceptP (i : Sq) (wi : ordinary b h i) (ni : ¬without U h i) : i=p :=
    hot i wi (fun ui => ni ⟨ui,wi.2⟩)
  have b4 := Ne.symm t.ne
  rcases jok with rfl|eq
  · obtain ⟨g,w⟩ := t.fresh fresh best.1 best.2
    exact (g.impossible b4 hp valid miss exceptP w).elim
  subst j
  refine ⟨?_,rfl⟩
  apply Classical.byContradiction
  intro hd
  obtain ⟨s,x,win⟩ := t.relay fresh best.1 best.2
  obtain ⟨S,g,_⟩ := chance b4 oh hp valid miss exceptP
  exact s.spent oh (by simp [without])
    (noLine.three (plainDiff _ _ _ ((opposites _ _).mp op).2 hd)) g x win

theorem exception_self (b h : Sq) : exception b h h=false := by simp [exception]

#print axioms Freed.onlyReply

end Three
end
end UT3.Kernel
