import UT3.Kernel.Slack

/-! When all unrestricted exits of h have been spent, offer what is left, at most two. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Three
open Guard Late

variable {a b c d f g h i j k p q r t x y z : Sq} {m n l : Nat} {Z U W S T R V L : Sites}
    {v : Profile} {e w : Grid} {B : Goal} {u : Board} {z' : Tile} {o : Option Sq} {turn : Bool}

structure Net (h b : Sq) (W S U R : Sites) : Prop extends Layout h b W S where
  subU : ∀ i, U i → W i
  subR : ∀ i, R i → W i

def allowSet (S R : Sites) (b : Sq) : Sites := fun i => (S i ∨ R i) ∨ i=b

set_option maxHeartbeats 320000 in
theorem Net.slack (g : Net h b W S U R) (fin : ∀ i, R i → ¬S i) (rp : R p)
    (time : n+2 ≤ size R + size U) :
    Slack (erase (fans h b W U R) h p) p h b W S (allowSet S (without R p) b) n := by
  let F := fans h b W U R
  let e := erase F h p
  let A := fun i => S i ∨ without R p i
  let L := plus A b
  have ub : ¬U b := fun t => g.nb (g.subU _ t)
  have hb := Ne.symm g.bh
  have nb := g.nb
  have nh := g.nh
  have su := g.subU
  have sr := g.subR
  have ss := g.sub
  have wp := sr _ rp
  have np := fin p rp
  have pb : p≠b := fun eq => nb (eq ▸ wp)
  have ph : p≠h := fun eq => nh (eq ▸ wp)
  have sb : ¬S b := fun t => nb (ss _ t)
  have no : ¬L p := by simp [L,plus,A,without,np,pb]
  have lp : ∀ i, plus S b i → L i := by unfold L A plus;grind
  have ls : ∀ i, A i → W i := by unfold A without;grind
  have lv : ∀ i, L i → plus W b i := by unfold L plus;grind
  have num : size A = 3+size R := by
    have t := partition A S
    have eq : size (fun i => A i ∧ S i) = size S := size_eq (by unfold A;grind)
    have eq' : size (fun i => A i ∧ ¬S i) = size (without R p) :=
      size_eq (by unfold A without;grind)
    rw [eq,eq',g.four] at t
    have := drop_eq rp
    unfold without at t
    omega
  have us := size_mono su
  have six := g.six
  have lim : size R ≤ 2 := by
    rw [← g.toLayout.two];exact size_mono fun i r => ⟨sr i r,fin i r⟩
  have big : size U=6 → ∀ i, W i → U i := by
    intro sixu i wi
    apply Classical.byContradiction
    intro no
    have drop := drop_eq wi
    have le : size U ≤ size (fun j => W j ∧ j≠i) :=
      size_mono fun j uj => ⟨su j uj,by grind⟩
    omega
  have low (i : Sq) (wi : W i) : n ≤ 3+size R+bit (U i) ∧ n ≤ 5+bit (U i) := by
    by_cases v : U i
    · rw [bit_true v];omega
    have nu : size U≠6 := fun eq => v (big eq i wi)
    omega
  have all (i j : Sq) (wi : W i) (wj : W j) : e i j :=
    ⟨.inl ⟨wi,wj⟩,fun v => nh (v.1 ▸ wi)⟩
  have cols (i : Sq) (wi : W i) (A' : Sites) (s : ∀ i, A' i → W i) :
      size A' + bit (U i) ≤ supply e (plus A' b) i := by
    by_cases ui : U i
    · rw [bit_true ui,← insert_eq (show ¬A' b from fun t => nb (s _ t))]
      apply size_mono
      rintro j (a|eq)
      · exact ⟨all i j wi (s j a),.inl a⟩
      subst j
      exact ⟨⟨.inr (.inr (.inr (.inr ⟨rfl,ui⟩))),by grind⟩,.inr rfl⟩
    rw [bit_false ui,Nat.add_zero]
    exact size_mono (fun j a => ⟨all i j wi (s j a),.inl a⟩)
  have brow : e b = U := by
    funext j
    have rb : ¬R b := fun t => nb (sr _ t)
    simp [e,F,erase,fans,g.bh,nb,ub,rb]
  have bcount (G : Sites) (gs : ∀ i, G i → W i) :
      size U + size G ≤ supply e G b + 6 := by
    have t := partition W G
    have eq : size (fun i => W i ∧ G i) = size G := size_eq (by grind)
    have le : size (fun i => U i ∧ ¬G i) ≤ size (fun i => W i ∧ ¬G i) :=
      size_mono fun i hi => ⟨su _ hi.1,hi.2⟩
    have y := partition U G
    unfold supply
    rw [brow]
    omega
  have clean := g.toLayout.web su sr
  have stop : ∀ i, F h i → ¬ S i := by rw [show F h=R from g.toLayout.row su sr];exact fin
  change Slack e p h b W S L n
  refine ⟨g.toLayout,wp,lp,lv,fun t => clean.bb t.1,all,
    fun i j hi v => clean.direct stop hi v.1,?_,
    Fund.start ?_ (.inr np),Fund.start ?_ (.inr (by simp [plus,np,pb])),
    Fund.start ?_ (.inr no),Fund.start ?_ (.inl (fun t => no t.1)),?_,?_,?_⟩
  · rw [bit_true no];omega
  · intro i wi
    have z : size S ≤ supply e S i := size_mono fun j sj => ⟨all i j wi (ss _ sj),sj⟩
    have := g.four
    omega
  · intro i wi
    have z := cols i wi S ss
    have := g.four
    have := low i wi
    omega
  · intro i wi
    have z := cols i wi A ls
    have := low i wi
    unfold L;omega
  · intro i li
    have z := cols i li.2 W (fun _ v => v)
    have := low i li.2
    rw [Nat.add_zero]
    have high : n+1 ≤ size W + bit (U i) := by omega
    have mon : supply e (plus W b) i ≤ supply e (fun _ => True) i := by
      unfold supply
      exact size_mono (fun j hj => ⟨hj.1,trivial⟩)
    exact Nat.le_trans (Nat.le_trans high z) mon
  · have z := bcount S ss
    have := g.four
    omega
  · have z := bcount A ls
    have mon : supply e A b ≤ supply e L b := by
      unfold supply
      exact size_mono (fun j hj => ⟨hj.1,.inl hj.2⟩)
    omega
  rw [brow];omega


theorem Net.empty (g : Net h b W S U R) (nil : ∀ i, ¬R i) (time : n ≤ 5)
    (run : Chase h b S L false n (fans h b W U R) (aim (fans h b W U R) h)) :
    False := by
  let F := fans h b W U R
  have web := g.toLayout.web g.subU g.subR
  have shut : emptyRow F h := by
    unfold emptyRow
    rw [show F h = R from g.toLayout.row g.subU g.subR]
    exact nil
  apply run.block
  rw [aim_empty shut]
  obtain ⟨a,sa⟩ := pick (S:=S) (by rw [g.four];decide)
  have wa := g.sub _ sa
  have room : n ≤ size (erase F a a a) := by
    have t := drop_eq wa
    have := g.six
    apply Nat.le_trans (show n ≤ size (fun i => W i ∧ i≠a) by omega)
    exact size_mono fun j hj => ⟨.inl ⟨wa,hj.1⟩,fun v => hj.2 v.2⟩
  have pair : ∀ q, erase F a a a q ↔ erase F a a q a := by
    intro q
    have yes : F a q ↔ F q a := web.sym a q
    unfold erase;grind
  intro B reply
  have next := reply.2 _ _ (allows_free a) (web.loops a wa)
  obtain ⟨v,hv,cap⟩ := locked (by simp [erase]) pair room _ next
  have ha : h≠a := by intro eq;exact g.nh (eq.symm ▸ wa)
  exact ⟨v,hv,.inl (cap _ ha),fun i _ ns => by rw [cap i (by grind)];simp⟩

theorem Net.finish (g : Net h b W S U R) (fin : ∀ i, R i → ¬S i)
    (time : n+1 ≤ size R + size U)
    (run : Chase h b S (allowSet S R b) false n (fans h b W U R) (aim (fans h b W U R) h)) :
    False := by
  induction n generalizing R with
  | zero => exact run.zero
  | succ n ih =>
    by_cases pos : 0 < size R
    case neg =>
      have := size_mono g.subU
      have := g.six
      exact g.empty (fun _ r => pos (size_pos r)) (by omega) run
    obtain ⟨p,rp⟩ := pick pos
    have wp := g.subR p rp
    have ph : p≠h := fun t => g.nh (t ▸ wp)
    have slot : fans h b W U R h p := .inr (.inl ⟨rfl,rp⟩)
    obtain ⟨j,x,mv⟩ := (run.move slot ⟨p,.inl ⟨wp,wp⟩,by grind⟩).at
    by_cases jh : j=h
    · subst j
      have nxt := mv.next (T:=allowSet S (without R p) b) (.inl rfl)
        ph (fun t => g.nb (t ▸ wp)) (.inr (.inl (.inr rp)))
        (by have := g.nb;unfold allowSet without;grind)
      have sub : ∀ i, without R p i → W i := fun i v => g.subR _ v.1
      have new : Net h b W S U (without R p) := ⟨g.toLayout,g.subU,sub⟩
      have eq : erase (erase (fans h b W U R) h p) p h = fans h b W U (without R p) := by
        apply grid_eq
        have nh := g.nh
        have bh := g.bh
        have uh : ¬U h := fun v => nh (g.subU _ v)
        unfold fans erase without;grind
      rw [eq] at nxt
      apply ih new (fun i hi => fin i hi.1) _ nxt
      have := drop_eq rp
      unfold without;omega
    have web := g.toLayout.web g.subU g.subR
    have vj := (web.only j p ((web.sym p j).mp x.1)).resolve_right jh
    have pb : p≠b := fun t => g.nb (t ▸ wp)
    exact (g.slack (n:=n) fin rp time).resist
      (.inr ⟨.inl (.inr rp),by simp [allowSet,without,fin _ rp,pb]⟩)
      (by unfold allowSet without;grind) x vj
      (fun i r => fin i (by have := r.1;rw [g.toLayout.row g.subU g.subR] at this;exact this)) (by
        have le : size R≤2 := by rw [←g.toLayout.two];exact size_mono fun i r => ⟨g.subR _ r,fin _ r⟩
        have drop : size (without R p)+1=size R := drop_eq rp
        refine Nat.le_trans ?_ (show size (without R p) ≤ 1 by omega)
        apply size_mono
        intro i y
        exact ⟨by have := y.1;rw [g.toLayout.row g.subU g.subR] at this;exact this,
          fun eq => y.2 ⟨rfl,eq⟩⟩) mv


end Three
end
end UT3.Kernel
