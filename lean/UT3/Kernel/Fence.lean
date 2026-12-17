import UT3.Kernel.CloseB

/-! Keep all ordinary offers in S, allowing just the last one to use a spare unvisited field. The field b itself need never be offered. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Three
open Guard Late

variable {a b c d f g h i j k p q r t x y z : Sq} {m n l : Nat} {Z U W S T R V L : Sites}
    {v : Profile} {e w : Grid} {B : Goal} {u : Board} {z' : Tile} {o : Option Sq} {turn : Bool}


open Prefix Shift Attack

structure Fence (e : Grid) (k : Sq) (V S L : Sites) (n : Nat) : Prop where
  sub : ∀ i, S i → L i
  flow : ∀ i j, S i → e i j → V j
  enough : Fund e k V S n 1
  final : Fund e k V L n 0
  openAll : Fund e k L (fun _ => True) (n+1) 0

theorem Fence.start (sub : ∀ i, S i → L i) (flow : ∀ i j, S i → e i j → V j)
    (out : ¬L k) (enough : ∀ i, V i → n ≤ supply e S i+1)
    (final : ∀ i, V i → n ≤ supply e L i)
    (room : ∀ i, L i → n+1 ≤ size (e i)) :
    Fence e k V S L n := by
  refine ⟨sub,flow,Fund.start enough (.inr (fun s => out (sub _ s))),
    Fund.start (fun i v => final i v) (.inr out),Fund.start ?_ (.inl out)⟩
  intro i t;simpa [supply] using room i t

theorem Fence.next (f : Fence e k V S L (n+1)) (x : e k j) (y : erase e k j j q) :
    Fence (erase (erase e k j) j q) q V S L n :=
  ⟨f.sub,fun i j s z => f.flow i j s z.1.1,f.enough.next x y,f.final.next x y,f.openAll.next x y⟩

theorem Fence.route (f : Fence e k V S L n) (x : e k j) (vj : V j) :
    Defend n (erase e k j) (aim (erase e k j) j) (Soft S L) := by
  induction n generalizing e k j with
  | zero => exact fun _ o => ⟨nilV,o.1 rfl,.stop⟩
  | succ n ih =>
    intro B reply
    by_cases ok : 0<supply (erase e k j) S j
    · obtain ⟨q,o,sq⟩ := pick ok
      have next := reply.next o (f.openAll.room x o (f.sub _ sq))
      rcases next.at with stop|⟨i,y,tail⟩
      · exact ⟨nilV,stop,.stop⟩
      obtain ⟨v,hv,c⟩ := ih (f.next x o) y (f.flow q i sq y.1.1) _ tail
      refine ⟨_,hv,?_⟩
      intro i ni
      rw [add_other (show i≠q by grind)]
      exact c _ ni
    have z := f.enough.live x vj
    have eq : n=0 := by omega
    subst n
    have pos := f.final.live x vj
    obtain ⟨q,o,lq⟩ := pick (S:=fun a => erase e k j j a ∧ L a)
      (by unfold supply at pos;omega)
    have next := reply.next o (f.openAll.room x o lq)
    rcases next.at with stop|⟨i,_,tail⟩
    · exact ⟨nilV,stop,.stop⟩
    exact ⟨_,tail.1 rfl,.one lq⟩

def remain (e : Grid) (h : Sq) (S : Sites) : Sites := fun i => S i ∨ e h i

structure Store (e : Grid) (h b : Sq) (W S : Sites) (m : Nat) : Prop where
  cols : ∀ i, W i → m+1 ≤ supply e S i
  side : m ≤ supply e S b
  cold : ∀ i, rest2 W S i → e b i

theorem Store.keep (s : Store e h b W S m) (g : Layout h b W S) (p : Sq) :
    Store (both e h p) h b W S m := by
  have bh := g.bh
  have ns : ¬S h := fun w => g.nh (g.sub _ w)
  have row (i : Sq) (vi : plus W b i) : supply e S i ≤ supply (both e h p) S i := by
    apply size_mono
    have ih := g.away vi
    unfold both erase;grind
  refine ⟨fun i w => Nat.le_trans (s.cols i w) (row _ (.inl w)),
    Nat.le_trans s.side (row _ (.inr rfl)),?_⟩
  intro i t
  have ih := g.away (i:=i) (.inl t.1)
  exact ⟨⟨s.cold _ t,by grind⟩,by grind⟩

theorem Store.lose (s : Store e h b W S (m+1)) (g : Layout h b W S) (sk : S k) (kj : k≠j) :
    Store (both e k j) h b W S m := by
  have nb := g.nb
  have wk := g.sub _ sk
  refine ⟨?_,?_,?_⟩
  · intro i wi
    have := oneLost e S i kj
    have := s.cols _ wi
    omega
  · have := oneLost e S b kj
    have := s.side
    omega
  intro i hi
  have ik : i≠k := fun u => hi.2 (u.symm ▸ sk)
  exact ⟨⟨s.cold i hi,by grind⟩,by grind⟩


theorem fenceAfter (g : Web e h b W S) (all : ∀ i, e h i → ¬S i) (hp : e h p)
    (w : Wide e b W S m) (s : Store e h b W S m) (time : n+1≤m+size (e h)) :
    Fence (erase e h p) p (plus W b) S (remain (erase e h p) h S) n := by
  have wp := g.top _ hp
  have ph := g.toLayout.away (i:=p) (.inl wp)
  have np := all _ hp
  have length := g.last all
  have bh := g.bh
  have eq (i : Sq) (q : plus W b i) : erase e h p i=e i := by
    have ih := g.toLayout.away q
    funext;unfold erase;grind
  have same (i : Sq) (q : plus W b i) (T : Sites) :
      supply (erase e h p) T i=supply e T i := by unfold supply;rw [eq _ q]
  refine Fence.start (fun _ a => .inl a)
    (fun i j z y => g.direct all (.inl z) y.1) (by simp [remain,erase,np]) ?_ ?_ ?_
  · intro i vi
    rw [same _ vi]
    rcases vi with wi|eq
    · have := s.cols _ wi;omega
    subst i; have := s.side;omega
  · intro i vi
    rw [same _ vi]
    have le : supply e S i ≤ supply e (remain (erase e h p) h S) i :=
      size_mono fun q a => ⟨a.1,.inl a.2⟩
    rcases vi with wi|ib
    · have := s.cols _ wi;omega
    subst i
    have side := s.side
    by_cases left : size (e h) ≤ 1
    · omega
    have count := drop_eq hp
    obtain ⟨q,hq,qp⟩ := pick (S:=without (e h) p) (by unfold without;omega)
    have ins : ¬(e b q ∧ S q) := fun t => all _ hq t.2
    have more : supply e S b + 1 ≤ supply e (remain (erase e h p) h S) b := by
      unfold supply;rw [←insert_eq ins]
      apply size_mono
      rintro i (z|rfl)
      · exact ⟨z.1,.inl z.2⟩
      exact ⟨s.cold _ ⟨g.top _ hq,all _ hq⟩,.inr ⟨hq,fun z => qp z.2⟩⟩
    omega
  intro i li
  have wi : W i := li.elim (g.sub _) (fun v => g.top _ v.1)
  rw [eq _ (.inl wi)]
  exact Nat.le_trans (by omega : n+1≤m+2) (Nat.le_trans (w.rich _ (.inl wi)) (size_mono fun _ z => z.1))

theorem fenced (g : Web e h b W S) (all : ∀ i, e h i → ¬S i)
    (w : Wide e b W S m) (s : Store e h b W S m) (time : n≤m+size (e h)) :
    Defend n e (aim e h) (Soft S (remain e h S)) := by
  induction n generalizing e with
  | zero => exact fun _ o => ⟨nilV,o.1 rfl,.stop⟩
  | succ n ih =>
    by_cases pos : 0<size (e h)
    · obtain ⟨p,hp⟩ := pick pos
      have f := fenceAfter g all hp w s time
      have wp := g.top p hp
      have ph := g.toLayout.away (i:=p) (.inl wp)
      have np : ¬remain (erase e h p) h S p := by simp [remain,erase,all _ hp]
      have more (v : Profile) (c : Soft S (remain (erase e h p) h S) v) :
          Soft S (remain e h S) (add p v) := by
        intro i ni
        obtain ⟨once,no⟩ := c i ni
        by_cases ip : i=p
        · subst i;simp [no np,remain,hp]
        rw [add_other ip]
        exact ⟨once,fun nt => no (fun z => nt (z.imp_right (fun y => y.1)))⟩
      intro B reply
      rcases (reply.next hp ⟨p,g.loops _ wp,by grind⟩).at with stop|⟨j,x,next⟩
      · exact ⟨nilV,stop,.stop⟩
      by_cases jh : j=h
      · subst j
        have new := g.pair (Ne.symm ph)
        have rest := g.drop hp
        obtain ⟨v,hv,cap⟩ := ih new (fun i hi => all i hi.1.1)
          (w.keep g.toLayout p) (s.keep g.toLayout p) (by omega) _ next
        refine ⟨_,hv,more _ ?_⟩
        intro i ni
        obtain ⟨once,no⟩ := cap i ni
        exact ⟨once,fun nt => no (fun z => nt (z.imp_right (fun y => y.1)))⟩
      have vj := (g.only j p ((g.sym p j).mp x.1)).resolve_right jh
      obtain ⟨v,hv,cap⟩ := f.route x vj _ next
      exact ⟨_,hv,more _ cap⟩
    have empty : emptyRow e h := fun j y => pos (size_pos y)
    rw [aim_empty empty]
    exact g.empty w (by omega)

#print axioms fenced


end Three
end
end UT3.Kernel
