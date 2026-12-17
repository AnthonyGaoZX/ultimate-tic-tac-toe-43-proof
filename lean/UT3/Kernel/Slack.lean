import UT3.Kernel.Dry

/-! Extending the bound by one X move when b and h are not opposite. If b is short by one, the only dangerous prefix would consist of moves into b alone. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Three
open Guard Late

variable {a b c d f g h i j k p q r t x y z : Sq} {m n l : Nat} {Z U W S T R V L : Sites}
    {v : Profile} {e w : Grid} {B : Goal} {u : Board} {z' : Tile} {o : Option Sq} {turn : Bool}

structure Slack (e : Grid) (k h b : Sq) (W S L : Sites) (n : Nat) : Prop
    extends Layout h b W S where
  wk : W k
  inside : ∀ i, plus S b i → L i
  member : ∀ i, L i → plus W b i
  no : ¬e b b
  all : ∀ i j, W i → W j → e i j
  flow : ∀ i j, plus S b i → e i j → plus W b j
  quota : n ≤ 5 + bit (¬L k)
  low : Fund e k W S n 2
  mid : Fund e k W (plus S b) n 1
  high : Fund e k W L n 0
  opens : Fund e k (fun i => L i ∧ W i) (fun _ => True) (n+1) 0
  bfree : n ≤ supply e S b + 2
  blast : n ≤ supply e L b + 1
  btotal : n ≤ size (e b)

theorem Slack.update (f : Slack e k h b W S L (n+1)) (x : e k b)
    (y : erase e k b b q) (sq : S q) :
    Slack (erase (erase e k b) b q) q h b W S L n := by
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
    fun i j vi z => f.flow _ _ vi z.1.1,?_,f.low.next x y,f.mid.next x y,f.high.next x y,
    f.opens.next x y,?_,?_,?_⟩
  · intro i j wi wj
    exact ⟨⟨f.all _ _ wi wj,by grind⟩,by grind⟩
  · have := f.quota
    have := bit_le (¬L k)
    omega
  · have := f.bfree
    have := cost S
    omega
  · have := f.blast
    have := cost L
    omega
  rw [row]
  have a := f.btotal
  have t := drop_eq y.1
  unfold without
  omega

theorem Slack.normal (f : Slack e k h b W S L (n+1)) (x : e k j)
    (wj : W j) (y : erase e k j j q) (sq : S q) :
    Bank (erase (erase e k j) j q) q b (plus W b) S L n := by
  let F := erase (erase e k j) j q
  have nb := f.nb
  have wq := f.sub _ sq
  have lq := f.inside _ (.inl sq)
  have w := f.wk
  have row : F b = e b := by funext i; unfold F erase;grind
  have same (T : Sites) : supply F T b = supply e T b := by unfold supply;rw [row]
  have qb : b≠q := by grind
  have room : n+1 ≤ size (F b) := row.symm ▸ f.btotal
  have empty : n ≤ supply F S b + 1 := by rw [same];have := f.bfree;omega
  have last : n ≤ supply F L b := by rw [same];have := f.blast;omega
  have ub : n ≤ supply F (plus S b) b + 1 := Nat.le_trans empty
    (Nat.add_le_add_right (size_mono fun _ t => ⟨t.1,.inl t.2⟩) _)
  have strong := f.high.next x y
  refine ⟨f.inside,f.member,fun i j vi z => f.flow _ _ vi z.1.1,
    fun bb => f.no bb.1.1,?_,?_,?_,?_,?_,fun no => (no lq).elim⟩
  · rintro i (wi|eq)
    · exact f.low.next x y i wi
    subst i
    unfold F at empty;simp [Guard.extra,qb];omega
  · rintro i (wi|eq)
    · exact f.mid.next x y i wi
    subst i
    simpa [Guard.extra,qb] using ub
  · rintro i (wi|eq)
    · exact strong i wi
    subst i
    simpa [Guard.extra,qb] using last
  · intro i li
    rcases f.member i li with wi|eq
    · exact f.opens.next x y i ⟨li,wi⟩
    subst i
    simpa [Guard.extra,qb,supply] using room
  intro i a hi ha ia
  have wi := f.sub _ hi
  have ge := strong i wi
  rcases f.member _ ha with wa|ab
  · have share : 2*(n+1) ≤ supply e L i + supply e S a + 1 + bit (¬ L k) := by
      have s := f.high i wi
      have c : 4 ≤ supply e S a :=
        f.four ▸ size_mono (S:=S) (T:=fun t => e a t ∧ S t)
          (fun t ht => ⟨f.all _ _ wa (f.sub _ ht),ht⟩)
      have := f.quota
      omega
    have first := both_cost ia x L S
    have second := both_cost ia y L S
    have lim : bit (i=k ∨ a=k) + bit (¬L k) ≤ 1 := by
      by_cases lk : L k
      · simp [lk,bit_le]
      have li := f.inside _ (.inl hi)
      have ik : i≠k := by grind
      have ak : a≠k := by grind
      simp [ik,ak,lk]
    have := bit_le (i=j ∨ a=j)
    omega
  subst a
  unfold F at empty
  omega

theorem Slack.space (f : Slack e k h b W S L (n+1)) (_wj : W j) (wq : W q) :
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

theorem Slack.settle (f : Slack e k h b W S L (n+1)) (act : S k ∨ T k ∧ ¬L k)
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
    have no : ¬L h := fun x => f.toLayout.away (f.member _ x) rfl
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
  have vi := bank.routes q i (.inl sq) t
  obtain ⟨v,hv,c⟩ := bank.route (.inl sq) t vi _ tail
  refine ⟨_,hv,last _ ?_⟩
  intro p np
  rw [add_other (show p≠q by grind)]
  exact c _ np

theorem Slack.resist (f : Slack e k h b W S L n) (act : S k ∨ T k ∧ ¬L k)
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
    exact ih f' (.inl sq) (fun _ h => h) leg (f'.flow _ _ (.inl sq) leg)
      (fun i r => sealed i r.1.1) (Nat.le_trans (size_mono fun _ v => v.1.1) last) move

#print axioms Slack.resist

end Three
end
end UT3.Kernel
