import UT3.Kernel.Release

/-! Counting outgoing slots when the active X row and O row may coincide. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Guard

variable {a b c d f g h i j k p q r t x y z : Sq} {m n l : Nat} {Z U W S T R V L : Sites}
    {v : Profile} {e w : Grid} {B : Goal}

def extra (e : Grid) (k : Sq) (T : Sites) (i : Sq) : Nat :=
  bit (i=k ∧ T i ∧ e i i)

def Fund (e : Grid) (k : Sq) (V T : Sites) (n l : Nat) :=
  ∀ i, V i → n + extra e k T i ≤ supply e T i + l

def debt (T : Sites) (i p q : Sq) := bit (i=p ∧ T q)

theorem spend (T : Sites) (i : Sq) (slot : e p q) :
    supply (erase e p q) T i + debt T i p q = supply e T i := by
  by_cases yes : i=p ∧ T q
  · obtain ⟨rfl,tq⟩ := yes
    have eq : supply (erase e i q) T i = size (without (fun j => e i j ∧ T j) q) := by
      apply size_eq
      unfold without erase
      grind
    rw [eq,debt,bit_true (And.intro rfl tq)]
    exact drop_eq (S:=fun j => e i j ∧ T j) ⟨slot,tq⟩
  rw [debt,bit_false yes,Nat.add_zero]
  apply size_eq
  unfold erase
  grind

theorem Fund.start (init : ∀ i, V i → n ≤ supply e T i + l)
    (no : ¬V k ∨ ¬T k) : Fund e k V T n l := by
  intro i hi
  rw [extra,bit_false (show ¬(i=k ∧ T i ∧ e i i) by grind),Nat.add_zero]
  exact init i hi

theorem Fund.live (f : Fund e k V T n l) (h : e k j) (hj : V j) :
    n ≤ supply (erase e k j) T j + l := by
  have t := f j hj
  have w := spend T j h
  have le : debt T j k j ≤ extra e k T j := by
    by_cases e : j=k
    · subst j
      simp [debt,extra,h]
    simp [debt,extra,e]
  omega

theorem Fund.next (f : Fund e k V T (n+1) l) (h : e k j) (o : erase e k j j q) :
    Fund (erase (erase e k j) j q) q V T n l := by
  intro i hi
  have s := f i hi
  have a := spend T i h
  have b := spend T i o
  suffices debt T i k j + debt T i j q + extra (erase (erase e k j) j q) q T i ≤
      1 + extra e k T i by omega
  by_cases ij : i=j
  · subst j
    have no : extra (erase (erase e k i) i q) q T i = 0 := by
      unfold extra
      rw [bit_false]
      unfold erase
      grind
    have le : debt T i k i ≤ extra e k T i := by
      by_cases ik : i=k
      · subst k; simp [debt,extra,h]
      simp [debt,extra,ik]
    have b : debt T i i q ≤ 1 := bit_le _
    omega
  rw [show debt T i j q = 0 by simp [debt,ij],Nat.add_zero]
  have one : debt T i k j ≤ 1 := bit_le _
  have two : extra (erase (erase e k j) j q) q T i ≤ 1 := bit_le _
  by_cases ik : i=k
  · have le : extra (erase (erase e k j) j q) q T i ≤ extra e k T i := by
      by_cases ok : i=q ∧ T i ∧ erase (erase e k j) j q i i
      · unfold extra
        rw [bit_true ok,bit_true (And.intro ik (And.intro ok.2.1 ok.2.2.1.1))]
        decide
      rw [extra,bit_false ok]
      omega
    omega
  have zero : debt T i k j = 0 := by simp [debt,ik]
  omega

theorem Fund.room (f : Fund e k L (fun _ => True) (n+1+1) 0) (h : e k j)
    (o : erase e k j j q) (hq : L q) :
    ∃ a, erase (erase e k j) j q q a := by
  have t := f.next h o _ hq
  obtain ⟨a,slot,_⟩ := pick (S:=fun a => erase (erase e k j) j q q a ∧ True) (by
    simp only [supply,and_true] at t ⊢;omega)
  exact ⟨a,slot⟩

def plus (S : Sites) (b : Sq) : Sites := fun i => S i ∨ i=b

structure Bank (e : Grid) (k b : Sq) (V S L : Sites) (n : Nat) : Prop where
  contain : ∀ i, plus S b i → L i
  member : ∀ i, L i → V i
  routes : ∀ i j, plus S b i → e i j → V j
  no : ¬e b b
  free : Fund e k V S n 2
  flex : Fund e k V (plus S b) n 1
  last : Fund e k V L n 0
  openAll : Fund e k L (fun _ => True) (n+1) 0
  share : ∀ i j, S i → L j → i≠j →
    2*n ≤ supply e L i + supply e S j + 1 + bit (¬L k)
  first : ¬L k → n=2 → (2 ≤ supply e (without L b) k ∨
    ∀ j, V j → 1 ≤ supply e S j)

theorem both_cost (ij : i≠j) (x : e k q) (T S : Sites) :
    supply e T i + supply e S j ≤
      supply (erase e k q) T i + supply (erase e k q) S j + bit (i=k ∨ j=k) := by
  have a := spend T i x
  have b := spend S j x
  suffices debt T i k q + debt S j k q ≤ bit (i=k ∨ j=k) by omega
  by_cases ik : i=k
  · simp [debt,ik,Ne.symm (show k≠j by grind),bit_le]
  by_cases jk : j=k
  · simp [debt,ik,jk,bit_le]
  simp [debt,ik,jk]

theorem Bank.next (f : Bank e k b V S L (n+1)) (x : e k j)
    (o : erase e k j j q) (hq : S q) :
    Bank (erase (erase e k j) j q) q b V S L n := by
  have inL := f.contain _ (.inl hq)
  refine ⟨f.contain,f.member,fun i j hi r => f.routes i j hi r.1.1,
    fun bb => f.no bb.1.1,f.free.next x o,f.flex.next x o,f.last.next x o,
    f.openAll.next x o,?_,fun no => (no inL).elim⟩
  intro i a hi ha ia
  have first := both_cost ia x L S
  have second := both_cost ia o L S
  have join := f.share i a hi ha ia
  have lim : bit (i=k ∨ a=k) + bit (¬L k) ≤ 1 := by
    by_cases lk : L k
    · simp [lk,bit_le]
    have li := f.contain _ (.inl hi)
    have ik : i≠k := by grind
    have ak : a≠k := by grind
    simp [ik,ak,lk]
  have := bit_le (i=j ∨ a=j)
  omega

theorem Bank.base (inL : ∀ i, plus S b i → L i) (sub : ∀ i, L i → V i)
    (rows : ∀ i j, plus S b i → e i j → V j) (bb : ¬e b b) (nk : ¬L k)
    (empty : ∀ i, V i → n ≤ supply e S i + 2)
    (middle : ∀ i, V i → n ≤ supply e (plus S b) i + 1)
    (final : ∀ i, V i → n ≤ supply e L i)
    (room : ∀ i, L i → n+1 ≤ size (e i))
    (wide : n=2 → 2 ≤ supply e (without L b) k ∨ ∀ j, V j → 1 ≤ supply e S j) :
    Bank e k b V S L n := by
  refine ⟨inL,sub,rows,bb, Fund.start empty (.inr (fun h => nk (inL _ (.inl h)))),
    Fund.start middle (.inr (fun h => nk (inL _ h))),
    Fund.start (fun i hi => final i hi) (.inr nk), Fund.start ?_ (.inl nk),?_,fun _ => wide⟩
  · intro i li
    simpa [supply] using room i li
  intro i j hi hj _
  have a := final i (sub i (inL i (.inl hi)))
  have t := empty j (sub j hj)
  rw [bit_true nk]
  omega

theorem Bank.left (f : Bank e k b V S L 2) (act : S k ∨ ¬L k)
    (x : e k j) (vj : V j) (gone : ∀ a, erase e k j j a → ¬S a)
    (o : erase e k j j b) (y : erase (erase e k j) j b b i) :
    ∃ a, erase (erase (erase e k j) j b) b i i a ∧ L a ∧ a≠b := by
  have vi := f.routes b i (.inr rfl) y.1.1
  have ib : i≠b := fun eq => f.no (eq ▸ y.1.1)
  have pay := f.last.next x o
  have last := pay.live y vi
  by_cases ij : i=j
  · obtain ⟨a,h,ha⟩ := pick (S:=fun a =>
        erase (erase (erase e k j) j b) b i i a ∧ L a) (by
      unfold supply at last;omega)
    exact ⟨a,h,ha,fun ab => h.1.2 ⟨ij,ab⟩⟩
  by_cases ok : 2 ≤ supply (erase e k j) L i
  · have enough : 0 < size (fun a => erase e k j i a ∧ L a ∧ a≠b) := by
      have v := drop_le (fun a => erase e k j i a ∧ L a) b
      rw [show (fun a => erase e k j i a ∧ L a ∧ a≠b) =
        (fun a => (erase e k j i a ∧ L a) ∧ a≠b) by funext a;simp [and_assoc]]
      unfold supply at ok
      omega
    obtain ⟨a,h,ha,ab⟩ := pick enough
    exact ⟨a,⟨⟨h,by grind⟩,by grind⟩,ha,ab⟩
  have pay := f.last i vi
  have loss := spend L i x
  have used : i=k ∧ L j := by
    by_cases u : i=k ∧ L j
    · exact u
    rw [debt,bit_false u] at loss
    omega
  obtain ⟨rfl,lj⟩ := used
  have empty : supply e S j = 0 := size_zero (fun a t => gone a ⟨t.1,by grind⟩ t.2)
  rcases act with sk|nk
  · have share := f.share i j sk lj ij
    have li := f.contain _ (.inl sk)
    rw [bit_false (not_not_intro li)] at share
    have := bit_le (i=i ∧ L j)
    unfold debt at loss
    omega
  · rcases f.first nk rfl with twice|any
    · obtain ⟨a,h,la,ab⟩ := pick (S:=fun a => erase e i j i a ∧ without L b a) (by
        have paid := spend (without L b) i x
        have small : debt (without L b) i i j ≤ 1 := bit_le _
        unfold supply at twice paid
        omega)
      exact ⟨a,⟨⟨h,by grind⟩,by grind⟩,la,ab⟩
    have := any j vj
    omega

def Soft (S L : Sites) (v : Profile) :=
  ∀ p, ¬S p → v p ≤ 1 ∧ (¬L p → v p = 0)

theorem Soft.stop : Soft S L nilV := by simp [Soft,nilV]

theorem Soft.one (ok : L i) : Soft S L (add i nilV) := by
  intro p _
  by_cases pi : p=i
  · subst i; simp [nilV,ok]
  simp [nilV,add_other pi]

theorem Bank.two (f : Bank e k b V S L 2) (act : S k ∨ ¬L k)
    (x : e k j) (vj : V j) (gone : ∀ a, erase e k j j a → ¬S a)
    (o : erase e k j j b)
    (reply : Replies 2 (erase e k j) (aim (erase e k j) j) B) :
    ∃ v, B v ∧ Soft S L v := by
  have lb := f.contain _ (.inr rfl)
  have next := reply.next o (f.openAll.room x o lb)
  rcases next.at with stop|⟨i,y,reply'⟩
  · exact ⟨nilV,stop,.stop⟩
  obtain ⟨a,h,la,ab⟩ := f.left act x vj gone o y
  have last := reply'.next h ((f.openAll.next x o).room y h la)
  rcases last.at with stop|⟨q,_,r⟩
  · exact ⟨_,stop,.one lb⟩
  refine ⟨_,r.1 rfl,?_⟩
  intro p _
  by_cases pb : p=b
  · subst p; simp [nilV,add_other (Ne.symm ab),lb]
  rw [add_other pb]
  by_cases pa : p=a
  · subst p;simp [nilV,la]
  simp [nilV,add_other pa]

theorem Bank.route (f : Bank e k b V S L n) (act : S k ∨ ¬L k)
    (x : e k j) (vj : V j) :
    Defend n (erase e k j) (aim (erase e k j) j) (Soft S L) := by
  induction n generalizing e k j with
  | zero => exact fun _ o => ⟨nilV,o.1 rfl,.stop⟩
  | succ n ih =>
    intro B reply
    by_cases safe : ∃ q, erase e k j j q ∧ S q
    · obtain ⟨q,o,hq⟩ := safe
      have next := reply.next o (f.openAll.room x o (f.contain _ (.inl hq)))
      rcases next.at with stop|⟨i,y,tail⟩
      · exact ⟨nilV,stop,.stop⟩
      obtain ⟨v,hv,good⟩ := ih (f.next x o hq) (.inl hq) y
        (f.routes q i (.inl hq) y.1.1) _ tail
      refine ⟨_,hv,?_⟩
      intro p hp
      rw [add_other (show p≠q by grind)]
      exact good p hp
    have gone : ∀ a, erase e k j j a → ¬S a := fun a h ha => safe ⟨a,h,ha⟩
    have zero : supply (erase e k j) S j = 0 := size_zero (fun a h => gone a h.1 h.2)
    have bound := f.free.live x vj
    cases n with
    | zero =>
      have pos := f.last.live x vj
      obtain ⟨q,o,lq⟩ := pick (S:=fun q => erase e k j j q ∧ L q)
        (by unfold supply at pos;omega)
      have next := reply.next o (f.openAll.room x o lq)
      rcases next.at with stop|⟨i,_,tail⟩
      · exact ⟨nilV,stop,.stop⟩
      exact ⟨_,tail.1 rfl,.one lq⟩
    | succ m =>
      have eq : m=0 := by omega
      subst m
      have pos := f.flex.live x vj
      obtain ⟨q,o,hq⟩ := pick (S:=fun q => erase e k j j q ∧ plus S b q)
        (by unfold supply at pos;omega)
      have qb := hq.resolve_left (gone _ o)
      subst q
      exact f.two act x vj gone o reply

#print axioms Bank.route

end Guard
end
end UT3.Kernel
