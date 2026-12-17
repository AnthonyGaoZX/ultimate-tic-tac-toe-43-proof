import UT3.Kernel.FirstNine

/-! When both hubs have arbitrary unspent pairs, all visits outside a single chosen field can still be restricted to their common neighbours. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

variable {a b c f g h i j k p q r t x y z : Sq} {m n : Nat} {Z U W S T R : Sites} {v : Profile}
    {e w F : Grid} {P : Goal}

theorem Core.redirect_at {g : Option Sq} {M : Sites} (permit : allows g p) (h : Core e W b c) (hp : W p)
    (limit : n - degree e b c p + size M ≤ 5)
    (hb : n - degree e b c p + supply e M b + bit (e b p) ≤ supply e W b)
    (hc : n - degree e b c p + supply e M c + bit (e c p) ≤ supply e W c) :
    Defend n e g (StrictTrim p (rest W M p)) := by
  intro B reply
  have count := h.row hp
  have pos : 0 < size ((erase e p p) p) := by rw [count];unfold degree;omega
  obtain ⟨j,hj⟩ := pick pos
  have play := reply.send permit (h.full p p hp hp) ⟨j,hj⟩
  refine intercept (by simp [erase]) (h.pair p) pos (by simp [rest,without]) ?_ B play
  intro q hq
  rw [count]
  exact (h.after hp limit hb hc).edge (h.direct_supply hp hb hc limit hq)

theorem Core.common_at {g : Option Sq} (permit : allows g p) (h : Core e W b c) (hp : W p)
    (time : n ≤ supply e W b + supply e W c) :
    Defend n e g (StrictTrim p (linked e W b c)) := by
  let R := without W p
  let G := linked e W b c
  let M := fun i => R i ∧ ¬G i
  let N := fun i => R i ∧ G i
  have d := drop_eq hp
  rw [h.six] at d
  have five : size R = 5 := by unfold R without;omega
  have all := partition R G
  change size N + size M = size R at all
  have quota (i : Sq) (hi : i=b ∨ i=c) :
      size N + supply e M i + bit (e i p) = supply e W i := by
    have ext := size_decomp (fun j => e i j ∧ W j) p
    rw [show (e i p ∧ W p) = e i p by simp [hp]] at ext
    let T := fun j => (e i j ∧ W j) ∧ j≠p
    have exactCount := partition T G
    have eq : size (fun j => T j ∧ G j) = size N := by
      apply size_eq
      unfold T N R G linked without
      grind
    have eq' : size (fun j => T j ∧ ¬G j) = supply e M i := by
      apply size_eq
      unfold T M R without
      grind
    rw [eq,eq'] at exactCount
    unfold supply at exactCount ⊢
    unfold T at exactCount
    omega
  have left := quota b (.inl rfl)
  have right := quota c (.inr rfl)
  have few : supply e M b + supply e M c ≤ size M := by
    have same : supply e M b + supply e M c = size (attached e M b c) + size (fun _ => False) := by
      apply eq_on_sum
      intro i
      by_cases m : M i
      · have nope : ¬(e b i ∧ e c i) := fun t => m.2 ⟨m.1.1,t⟩
        by_cases x : e b i <;> by_cases y : e c i <;> simp [attached,m,x,y] <;> grind
      simp [m,attached]
    rw [same,size_none,Nat.add_zero]
    exact size_mono fun i hi => hi.1
  have enough : n-degree e b c p ≤ size N := by unfold degree;omega
  intro B reply
  obtain ⟨v,hv,cap⟩ := h.redirect_at permit (n:=n) (M:=M) hp (by omega) (by omega) (by omega) B reply
  refine ⟨v,hv,cap.mono ?_⟩
  intro i hi
  exact Classical.byContradiction (fun bad => hi.2 ⟨hi.1,bad⟩)

theorem Core.common (h : Core e W b c) (hp : W p)
    (time : n ≤ supply e W b + supply e W c) :
    Defend n e none (StrictTrim p (linked e W b c)) :=
  h.common_at (allows_free p) hp time

variable {G : Prop}

def Quiet (G : Prop) (b c : Sq) (T : Sites) (v : Profile) : Prop :=
  noLine (fun i => (i=b ∧ G) ∨ i=c ∨ (i≠b ∧ 0<v i ∧ (T i → 2≤v i)))

theorem Quiet.alone (cap : Alone b v) : Quiet G b c T v := by
  apply noLine.sub (noLine.pair b c)
  intro i hi
  by_cases ne : i=b
  · exact .inl ne
  have := cap i ne
  unfold pair
  grind

theorem Quiet.more (h : Quiet G b c T v) (pin : i=b ∨ i=c) :
    Quiet G b c T (inc i n v) := by
  apply noLine.sub h
  intro j
  unfold inc
  split <;> grind

theorem Core.quiet (h : Core e W b c) (time : n ≤ supply e W b + supply e W c)
    (sub : ∀ i, linked e W b c i → T i) :
    Defend n e none (Quiet G b c T) := by
  obtain ⟨p,hp,safe⟩ := extend_trio (a:=b) (b:=b) (c:=c) (T:=W)
    (by rw [h.six];decide) (by unfold Kernel.pair trio; grind) (noLine.pair b c)
  intro B reply
  obtain ⟨v,hv,cap⟩ := h.common hp time B reply
  refine ⟨v,hv,safe.sub ?_⟩
  intro i hi
  by_cases same : i=p
  · exact .inr same
  obtain ⟨one,zero⟩ := cap.mono sub i same
  unfold Kernel.pair
  by_cases ti : T i <;> grind

def Fits (G : Prop) (a b c f : Sq) := f=a ∨ outer a b c f ∧ (G → ¬through b c f)

theorem Arena.choose (h : Arena e a b c) (dest : Fits G a b c f)
    (time : n ≤ supply e (outer a b c) b + supply e (outer a b c) c)
    (sub : ∀ i, linked e (outer a b c) b c i → T i) :
    Defend n e (aim e f) (Quiet G b c T) := by
  rcases dest with ea|⟨ok,no⟩
  · subst f
    rw [aim_empty h.dead]
    exact h.toCore.quiet time sub
  intro B reply
  have permit : allows (aim e f) f := .inr (aim_open (h.full f f ok ok))
  obtain ⟨v,hv,cap⟩ := h.toCore.common_at permit ok time B reply
  refine ⟨v,hv,?_⟩
  by_cases yes : G
  · apply (noLine.three (no yes)).sub
    intro i hi
    by_cases same : i=f
    · exact .inr (.inr same)
    obtain ⟨one,zero⟩ := cap.mono sub i same
    unfold trio
    by_cases ti : T i <;> grind
  apply (noLine.pair c f).sub
  intro i hi
  by_cases same : i=f
  · exact .inr same
  obtain ⟨one,zero⟩ := cap.mono sub i same
  unfold pair
  by_cases ti : T i <;> grind

theorem Arena.exit (h : Arena e a b c) (dest : Fits G a b c f)
    (gone : ¬e b f) (time : n ≤ outlay e a b c)
    (sub : ∀ i, linked e (outer a b c) b c i → T i) :
    Secure n (edge e b f) (some b) (Quiet G b c T) := by
  intro B play
  have bf : b≠f := by
    have := h.diff.1
    unfold Fits outer others at dest;grind
  rcases leave bf h.bb gone (fun i => (h.sym _ _).mp) play with
    ⟨v,hv,cap⟩|⟨D,hd,le,tail⟩
  · exact ⟨v,hv,Quiet.alone cap⟩
  have hw := h.clipLeft D
  have count := h.countLeft hd
  have bit := bit_le (clip e b D b c)
  unfold outlay costed at count time
  obtain ⟨v,hv,ok⟩ := hw.choose dest (n:=n-(size D+1)) (T:=T) (by omega)
    (fun i hi => sub i ⟨hi.1,hi.2.1.1,hi.2.2.1⟩) _ tail
  exact ⟨_,hv,ok.more (.inl rfl)⟩

theorem Arena.pass (s : Arena e a b c) (dest : Fits G a b c f)
    (goneF : ¬e b f) (kc : k≠c) (kb : k≠b)
    (missing : ¬e c k) (missing' : ¬e k b)
    (time : n ≤ outlay e a b c + 1)
    (sub : ∀ i, linked e (outer a b c) b c i → T i) :
    Secure n (corridor e f b k c) (some c) (Quiet G b c T) := by
  intro B play
  have cb := Ne.symm s.ne
  let F := edge (edge e b f) k b
  have used : ¬ F c c := by
    have := s.cc
    unfold F edge
    grind
  have gone : ¬ F c k := by unfold F edge; grind
  have mirror : ∀ i, F c i → F i c := by
    intro i
    have := s.sym c i
    unfold F edge
    grind
  rcases leave (Ne.symm kc) used gone mirror play with ⟨v,hv,alone⟩|⟨D,subD,leq,tail⟩
  · refine ⟨v,hv,(noLine.pair b c).sub ?_⟩
    intro i hi
    by_cases ic : i=c
    · exact .inr ic
    have := alone i ic
    unfold pair
    grind
  have core : ∀ i, D i → e c i := by unfold F edge at subD; grind
  have same : clip F c D = edge (edge (clip e c D) b f) k b := by
    have cb := s.ne.symm
    have ca := s.diff.2.1
    have fc : f≠c := by unfold Fits outer at dest;grind
    apply grid_eq
    unfold F edge clip
    grind
  rw [same] at tail
  have kb' : ¬ edge (clip e c D) b f k b := by unfold edge clip; grind
  have next := tail.next (r:=b) (.inr ⟨rfl,rfl⟩)
    ⟨f,.inl (.inr ⟨rfl,rfl⟩),by grind⟩
  rw [remove_edge kb'] at next
  have amount := s.countRight core
  obtain ⟨v,hv,ok⟩ := (s.clipRight D).exit dest (fun v => goneF v.1) (n:=n-(size D+1)) (T:=T) (by omega)
    (fun i hi => sub i ⟨hi.1,hi.2.1.1,hi.2.2.1⟩) _ next
  exact ⟨_,hv,ok.more (.inr rfl)⟩

def MidIf (G : Prop) (a b : Sq) (U : Sites) (v : Profile) : Prop :=
  noLine (fun i => (i=b ∧ G ∧ 2 ≤ v i) ∨
    (others a b i ∧ 0 < v i ∧ (U i → 2 ≤ v i)))

theorem other_exit_if (diff : different a b c) (sub : ∀ i, U i → others a b i)
    (dest : Fits G a b c f) (fresh : ¬U f)
    (uk : U k) (time : n ≤ 5+size U)
    (O : Replies n (erase (erase (edge (wheel a b U) b f) b k) k c)
        (aim (erase (erase (edge (wheel a b U) b f) b k) k c) c) (shift P k)) :
    ∃ v, P v ∧ MidIf G a b U v := by
  have ab := diff.1
  have ac := diff.2.1
  have bc := diff.2.2
  have ka := (sub k uk).1
  have kb := (sub k uk).2
  have atK := sub k uk
  have atC : others a b c := ⟨Ne.symm ac,Ne.symm bc⟩
  have s := base_ok diff sub uk
  have cost := base_size diff sub uk
  have link : ∀ i, linked (base a b k c U) (outer a b c) b c i → without U k i := by
    intro i hi
    have hb := hi.2.1
    unfold base both erase wheel others at hb
    unfold without
    grind
  suffices ∃ v, shift P k v ∧ Quiet G b c (without U k) v by
    obtain ⟨v,hv,cap⟩ := this
    refine ⟨add k v,hv,noLine.sub cap ?_⟩
    intro i hi
    by_cases ib : i=b
    · exact .inl ⟨ib,by unfold others at hi;grind⟩
    by_cases ic : i=c
    · exact .inr (.inl ic)
    right;right
    refine ⟨ib,?_⟩
    by_cases ik : i=k
    · subst i
      simp [ib,add_here,uk] at hi
      grind [without]
    rw [add_other ik] at hi
    grind [without]
  have gap : ¬base a b k c U b f := by
    unfold base both erase wheel others;grind
  have cf : c≠f := by unfold Fits outer at dest;grind
  have kf : k≠f := fun eq => fresh (eq ▸ uk)
  by_cases kc : k=c
  · subst c
    have reverse : erase (erase (edge (wheel a b U) b f) b k) k k k b := by
      unfold erase edge wheel
      grind
    have space : erase (erase (erase (edge (wheel a b U) b f) b k) k k) k b b f := by
      unfold erase edge
      grind
    have next := O.next reverse ⟨f,space⟩
    have eq : erase (erase (erase (edge (wheel a b U) b f) b k) k k) k b =
        edge (base a b k k U) b f := by
      apply grid_eq
      unfold base both erase edge
      grind
    rw [eq] at next
    rw [bit_false (show ¬k≠k by simp)] at cost
    exact s.exit (n:=n) dest gap (by omega) link _ next
  · have loop : erase (erase (edge (wheel a b U) b f) b k) k c c c := by
      unfold erase edge wheel
      grind
    have space : erase (erase (erase (edge (wheel a b U) b f) b k) k c) c c c k := by
      unfold erase edge wheel
      grind
    have next := O.next loop ⟨k,space⟩
    have eq : erase (erase (erase (edge (wheel a b U) b f) b k) k c) c c =
        corridor (base a b k c U) f b k c := by
      apply grid_eq
      unfold corridor base both erase edge wheel
      grind
    rw [eq] at next
    rw [bit_true kc] at cost
    have miss1 : ¬base a b k c U c k := by simp [base,both,erase]
    have miss2 : ¬base a b k c U k b := by simp [base,both,erase]
    exact s.pass (n:=n) dest gap kc kb miss1 miss2 (by omega) link _ next

def Suitable (a b c f : Sq) := f=a ∨ outer a b c f ∧ ¬through b c f

theorem other_exit (diff : different a b c) (sub : ∀ i, U i → others a b i)
    (dest : Suitable a b c f) (fresh : ¬U f)
    (uk : U k) (time : n ≤ 5+size U)
    (O : Replies n (erase (erase (edge (wheel a b U) b f) b k) k c)
        (aim (erase (erase (edge (wheel a b U) b f) b k) k c) c) (shift P k)) :
    ∃ v, P v ∧ Mid a b U v := by
  have fit : Fits True a b c f := by unfold Suitable at dest;unfold Fits;grind
  obtain ⟨v,hv,ok⟩ := other_exit_if diff sub fit fresh uk time O
  exact ⟨v,hv,by simpa [MidIf,Mid] using ok⟩

theorem before_release (diff : different a b c) (sub : ∀ i, U i → others a b i)
    (uk : U k) (time : n ≤ 5+size U)
    (O : Replies n (erase (erase (circle a b U) b k) k c)
        (aim (erase (erase (circle a b U) b k) k c) c) (shift P k)) :
    ∃ v, P v ∧ Mid a b U v :=
  other_exit diff sub (f:=a) (.inl rfl) (fun y => (sub _ y).1 rfl) uk time O

#print axioms Core.common
#print axioms before_release

end
end UT3.Kernel
