import UT3.Kernel.AvoidB

/-! When u ≤ 4, all ordinary rows have at least u exits into the four safe fields. Only b can be short. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Three
open Guard Late

variable {a b c d f g h i j k p q r t x y z : Sq} {m n l : Nat} {Z U W S T R V L : Sites}
    {v : Profile} {e w : Grid} {B : Goal} {u : Board} {z' : Tile} {o : Option Sq} {turn : Bool}


open Prefix Shift Attack

structure Slim (e : Grid) (k h b : Sq) (W S L : Sites) (n : Nat) : Prop
    extends Layout h b W S where
  wk : W k
  inside : ∀ i, S i → L i
  member : ∀ i, L i → W i
  no : ¬e b b
  all : ∀ i j, W i → W j → e i j
  flow : ∀ i j, S i → e i j → plus W b j
  low : Fund e k W S n 0
  high : Fund e k W L n 0
  opens : Fund e k (fun i => L i) (fun _ => True) (n+1) 0
  bfree : n ≤ supply e S b + 2
  blast : n ≤ supply e L b + 1

theorem Slim.update (f : Slim e k h b W S L (n+1)) (x : e k b)
    (y : erase e k b b q) (sq : S q) :
    Slim (erase (erase e k b) b q) q h b W S L n := by
  have wk := f.wk
  have nb := f.nb
  have kb : k≠b := fun t => nb (t ▸ wk)
  have row : erase (erase e k b) b q b = without (e b) q := by
    funext i
    simp [erase,without,Ne.symm kb]
  have cost (T : Sites) :
      supply e T b ≤ supply (erase (erase e k b) b q) T b + 1 := by
    unfold supply
    rw [row]
    apply Nat.le_trans (drop_le (fun i => e b i ∧ T i) q)
    exact Nat.add_le_add_right (size_mono (fun i hi => ⟨⟨hi.1.1,hi.2⟩,hi.1.2⟩)) _
  refine ⟨f.toLayout,f.sub _ sq,f.inside,f.member,fun v => f.no v.1.1,?_,
    fun i j vi z => f.flow _ _ vi z.1.1,f.low.next x y,f.high.next x y,
    f.opens.next x y,?_,?_⟩
  · intro i j wi wj
    exact ⟨⟨f.all _ _ wi wj,by grind⟩,by grind⟩
  · have := f.bfree
    have := cost S
    omega
  · have := f.blast
    have := cost L
    omega

theorem Slim.normal (f : Slim e k h b W S L (n+1)) (x : e k j)
    (wj : W j) (y : erase e k j j q) (sq : S q) :
    Fence (erase (erase e k j) j q) q (plus W b) S L n := by
  let F := erase (erase e k j) j q
  have nb := f.nb
  have wq := f.sub _ sq
  have wk := f.wk
  have row : F b = e b := by funext i;unfold F erase;grind
  have same (T : Sites) : supply F T b = supply e T b := by unfold supply;rw [row]
  have bq : b≠q := by grind
  refine ⟨f.inside,fun i j si z => f.flow i j si z.1.1,?_,?_,f.opens.next x y⟩
  · rintro i (wi|ib)
    · have := f.low.next x y i wi;omega
    subst i
    have val : n ≤ supply F S b+1 := by rw [same];have := f.bfree;omega
    simpa [Guard.extra,bq] using val
  rintro i (wi|ib)
  · exact f.high.next x y i wi
  subst i
  have val : n ≤ supply F L b := by rw [same];have := f.blast;omega
  simpa [Guard.extra,bq] using val

theorem Slim.space (f : Slim e k h b W S L (n+1)) (_wj : W j) (wq : W q) :
    ∃ i, erase (erase e k j) j q q i := by
  have big : size W ≤ size (e q) := size_mono fun i wi => f.all _ _ wq wi
  have cost1 := drop_le (e q) j
  have cost2 := drop_le (without (e q) j) q
  have many : size (without (without (e q) j) q) ≤ size (erase (erase e k j) j q q) := by
    apply size_mono
    unfold without erase
    grind
  have six := f.six
  unfold without at many cost2
  exact pick (by omega)

theorem Slim.settle (f : Slim e k h b W S L (n+1)) (act : S k ∨ T k ∧ ¬L k)
    (sub : ∀ i, L i → T i) (wj : W j) (x : e k j)
    (risk : Hit h b S T (n+1) e k j) : False := by
  have pick1 := drop_le S j
  have card := f.four
  obtain ⟨q,sq,qj⟩ := pick (S:=fun i => S i ∧ i≠j) (by omega)
  have wq := f.sub _ sq
  have y : erase e k j j q := ⟨f.all j q wj wq,fun t => qj t.2⟩
  have bank := f.normal x wj y sq
  apply risk.block (f.toLayout.away (i:=k) (.inl f.wk)) (act.imp_right And.left)
  intro B reply
  have next := reply.next y (f.space wj wq)
  have last (v : Profile) (c : Soft S L v) : Stop h b S T (add k v) := by
    have hk : h≠k := Ne.symm (f.toLayout.away (i:=k) (.inl f.wk))
    have ns : ¬S h := fun x => f.nh (f.sub _ x)
    have no : ¬L h := fun x => f.toLayout.away (.inl (f.member _ x)) rfl
    refine ⟨.inl (by rw [add_other hk];exact (c _ ns).2 no),?_⟩
    intro i ih ns
    obtain ⟨le,empty⟩ := c i ns
    by_cases ik : i=k
    · subst i
      obtain ⟨tk,nk⟩ := act.resolve_left ns
      simp [tk,empty nk]
    rw [add_other ik]
    exact ⟨le,fun nt => empty (fun x => nt (sub i x))⟩
  rcases next.at with stop|⟨i,t,tail⟩
  · exact ⟨nilV,stop,last _ .stop⟩
  have vi := bank.flow q i sq t
  obtain ⟨v,hv,c⟩ := bank.route t vi _ tail
  refine ⟨_,hv,last _ ?_⟩
  intro p np
  rw [add_other (show p≠q by grind)]
  exact c _ np

theorem Slim.resist (f : Slim e k h b W S L n) (act : S k ∨ T k ∧ ¬L k)
    (sub : ∀ i, L i → T i) (x : e k j) (vj : plus W b j)
    (sealed : ∀ i, e h i → ¬S i) (last : size (e h)≤1) (risk : Hit h b S T n e k j) : False := by
  induction n generalizing e k j T with
  | zero =>
    obtain ⟨u,t,tiny,_,leg,win⟩ := risk
    have safe := t.landed leg (f.toLayout.away (i:=k) (.inl f.wk)) (act.imp_right And.left)
    have r := no_force_first (n:=0) win safe
    have forced := r.1 rfl
    obtain ⟨l,hl,c⟩ := budget_pull leg forced
    apply t.contra tiny ⟨l,hl,c⟩
    have hk : h≠k := Ne.symm (f.toLayout.away (i:=k) (.inl f.wk))
    refine ⟨.inl (by rw [add_other hk];rfl),?_⟩
    intro i ih ns
    by_cases ik : i=k
    · subst i
      have tk := (act.resolve_left ns).1
      simp [nilV,tk]
    simp [add_other ik,nilV]
  | succ n ih =>
    rcases vj with wj|eq
    · exact f.settle act sub wj x risk
    subst j
    have next : Chase h b S L false (n+1) (erase e k b) (aim (erase e k b) b) := by
      apply risk.next (.inr rfl) (f.toLayout.away (i:=k) (.inl f.wk))
        (fun eq => f.nb (eq ▸ f.wk)) (act.imp_right And.left)
      intro i _ si li
      refine ⟨?_,sub i li⟩
      rintro rfl
      exact (act.resolve_left si).2 li
    by_cases available : 0 < supply e S b
    case neg =>
      have enough := f.bfree
      exact next.small (by omega) (fun i r => sealed i r.1)
        (Nat.le_trans (size_mono fun _ v => v.1) last) (fun i r si => available (size_pos (S:=fun j => e b j ∧ S j) (p:=i) ⟨r.1,si⟩))
    obtain ⟨q,bq,sq⟩ := pick available
    have nb := f.nb
    have qb : q≠b := fun t => nb (t ▸ f.sub _ sq)
    have kb : k≠b := fun t => nb (t ▸ f.wk)
    have y : erase e k b b q := ⟨bq,by grind⟩
    have f' := f.update x y sq
    have play := next.move y ⟨q,f'.all _ _ f'.wk f'.wk⟩
    obtain ⟨z,leg,move⟩ := play.at
    exact ih f' (.inl sq) (fun _ h => h) leg (f'.flow _ _ sq leg)
      (fun i r => sealed i r.1.1) (Nat.le_trans (size_mono fun _ v => v.1.1) last) move


#print axioms Slim.resist


def rem (S R : Sites) : Sites := fun i => S i ∨ R i

theorem Net.slim (g : Net h b W S U R) (fin : ∀ i, R i → ¬S i) (rp : R p)
    (small : size U≤4) (time : n+2 ≤ size R+size U) :
    Slim (erase (fans h b W U R) h p) p h b W S (rem S (without R p)) n := by
  let F := fans h b W U R
  let e := erase F h p
  let L := rem S (without R p)
  have nb := g.nb
  have nh := g.nh
  have bh := g.bh
  have wp := g.subR _ rp
  have ns := fin _ rp
  have np : ¬L p := by simp [L,rem,without,ns]
  have sl : ∀ i, S i → L i := fun i si => .inl si
  have lw : ∀ i, L i → W i := fun i li => li.elim (g.sub i) (fun z => g.subR _ z.1)
  have all (i j : Sq) (wi : W i) (wj : W j) : e i j :=
    ⟨.inl ⟨wi,wj⟩,fun v => nh (v.1 ▸ wi)⟩
  have two : size R≤2 := by
    rw [←g.toLayout.two];exact size_mono fun i ri => ⟨g.subR _ ri,fin _ ri⟩
  have four := g.four
  have six := g.six
  have num : size L=3+size R := by
    have t := partition L S
    have eq : size (fun i => L i ∧ S i) = size S := size_eq (by unfold L rem;grind)
    have eq' : size (fun i => L i ∧ ¬S i) = size (without R p) :=
      size_eq (by unfold L rem without;grind)
    rw [eq,eq'] at t
    have := drop_eq rp
    unfold without at t
    omega
  have web := g.toLayout.web g.subU g.subR
  have sr := g.subR
  have sub := g.subU
  have brow : e b=U := by
    funext i;unfold e F fans erase;grind
  have coat (T : Sites) (subT : ∀ i, T i → W i) :
      size T + size U ≤ supply e T b + 6 := by
    have split := partition W U
    have eq : size (fun i => W i ∧ U i) = size U := size_eq (by grind)
    have parts := partition T U
    have eq' : size (fun i => T i ∧ U i) = supply e T b := by
      unfold supply;rw [brow];apply size_eq;grind
    have le : size (fun i => T i ∧ ¬U i) ≤ size (fun i => W i ∧ ¬U i) :=
      size_mono (fun _ z => ⟨subT _ z.1,z.2⟩)
    omega
  refine ⟨g.toLayout,wp,sl,lw,?_,all,?_,Fund.start ?_ (.inr ns),Fund.start ?_ (.inr np),
    Fund.start ?_ (.inl np),?_,?_⟩
  · exact fun t => web.bb t.1
  · intro i j si y
    exact web.direct (by rw [g.toLayout.row g.subU g.subR];exact fin) (.inl si) y.1
  · intro i wi
    have t : size S ≤ supply e S i := size_mono fun a sa => ⟨all _ _ wi (g.sub _ sa),sa⟩
    change n ≤ supply e S i+0
    omega
  · intro i wi
    have t : size L ≤ supply e L i := size_mono fun a sa => ⟨all _ _ wi (lw _ sa),sa⟩
    change n ≤ supply e L i+0
    omega
  · intro i li
    have t : size W ≤ supply e (fun _ => True) i := size_mono fun a wa => ⟨all _ _ (lw _ li) wa,True.intro⟩
    change n+1 ≤ supply e (fun _ => True) i+0
    omega
  · have := coat S g.sub
    change n≤supply e S b+2
    omega
  have := coat L lw
  change n≤supply e L b+1
  omega

theorem Net.endSlim (g : Net h b W S U R) (fin : ∀ i, R i → ¬S i)
    (small : size U≤4) (time : n+1 ≤ size R + size U)
    (run : Chase h b S (rem S R) false n (fans h b W U R) (aim (fans h b W U R) h)) :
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
      have nxt := mv.next (T:=rem S (without R p)) (.inl rfl)
        ph (fun t => g.nb (t ▸ wp)) (.inr (.inr rp))
        (by have := g.nb;unfold rem without;grind)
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
    exact (g.slim (n:=n) fin rp small time).resist
      (.inr ⟨.inr rp,by simp [rem,without,fin _ rp]⟩)
      (by unfold rem without;grind) x vj
      (fun i r => fin i (by have := r.1;rw [g.toLayout.row g.subU g.subR] at this;exact this)) (by
        have le : size R≤2 := by rw [←g.toLayout.two];exact size_mono fun i r => ⟨g.subR _ r,fin _ r⟩
        have drop : size (without R p)+1=size R := drop_eq rp
        refine Nat.le_trans ?_ (show size (without R p) ≤ 1 by omega)
        apply size_mono
        intro i y
        exact ⟨by have := y.1;rw [g.toLayout.row g.subU g.subR] at this;exact this,
          fun eq => y.2 ⟨rfl,eq⟩⟩) mv



#print axioms Net.endSlim

end Three
end
end UT3.Kernel
