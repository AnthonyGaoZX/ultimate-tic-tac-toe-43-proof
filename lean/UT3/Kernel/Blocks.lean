import UT3.Kernel.Funds

/-! Two protected fields and one other hub. Counting conditions for the last one or two offers. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Guard

variable {a b c d f g h i j k p q r t x y z : Sq} {m n l : Nat} {Z U W S T R V L : Sites}
    {v : Profile} {e w : Grid} {B : Goal}

structure Layout (h b : Sq) (W S : Sites) : Prop where
  sub : ∀ i, S i → W i
  bh : b≠h
  nb : ¬W b
  nh : ¬W h
  six : size W=6
  four : size S=4

def rest2 (W S : Sites) : Sites := fun i => W i ∧ ¬S i

theorem Layout.two (g : Layout h b W S) : size (rest2 W S) = 2 := by
  have r := partition W S
  have eq : size (fun i => W i ∧ S i) = size S := size_eq (by have := g.sub;grind)
  rw [eq,g.six,g.four] at r
  unfold rest2
  omega

theorem Layout.away (g : Layout h b W S) (vi : plus W b i) : i≠h := by
  have := g.nh
  have := g.bh
  unfold plus at vi
  grind

theorem Layout.inside (g : Layout h b W S) (si : plus S b i) : plus W b i :=
  si.imp (g.sub i) id

structure Web (e : Grid) (h b : Sq) (W S : Sites) : Prop extends Layout h b W S where
  sym : Sym e
  only : ∀ i j, e i j → plus W b i ∨ i=h
  top : ∀ i, e h i → W i
  bb : ¬e b b
  loops : ∀ i, W i → e i i

structure Wide (e : Grid) (b : Sq) (W S : Sites) (m : Nat) : Prop where
  rich : ∀ i, plus W b i → m+2 ≤ supply e (plus W b) i
  choice : ∃ p, rest2 W S p ∧ m+2 ≤ supply e W p

theorem supply_cut (e : Grid) (i j : Sq) (S : Sites) :
    supply e S i ≤ supply e (without S j) i + 1 := by
  apply Nat.le_trans (drop_le (fun a => e i a ∧ S a) j)
  exact Nat.add_le_add_right (size_mono fun a ha => ⟨ha.1.1,ha.1.2,ha.2⟩) _

theorem supply_plus (e : Grid) (i j : Sq) (S : Sites) :
    supply e (plus S j) i ≤ supply e S i + 1 := by
  apply Nat.le_trans (supply_cut e i j _)
  exact Nat.add_le_add_right (size_mono (fun a ha => ⟨ha.1,ha.2.1.resolve_right ha.2.2⟩)) _

theorem Wide.mid (w : Wide e b W S m) (g : Layout h b W S)
    (vi : plus W b i) : m ≤ supply e (plus S b) i := by
  have a := w.rich i vi
  have u : supply e (plus W b) i ≤ supply e (plus S b) i + size (rest2 W S) := by
    apply Nat.le_trans _ (union_bound (fun j => e i j ∧ plus S b j) (rest2 W S))
    apply size_mono
    unfold plus rest2
    grind
  rw [g.two] at u
  omega

theorem Wide.outer (w : Wide e b W S m) (vi : W i) :
    m+1 ≤ supply e W i := by
  have := w.rich i (.inl vi)
  have := supply_plus e i b W
  omega

theorem Web.direct (g : Web e h b W S) (all : ∀ i, e h i → ¬ S i)
    (row : plus S b i) (slot : e i j) : plus W b j := by
  have back := (g.sym i j).mp slot
  rcases g.only j i back with done|eq
  · exact done
  subst j
  exact (row.elim (all _ back) (fun t => g.nb (t ▸ g.top _ back))).elim

theorem Web.last (g : Web e h b W S) (all : ∀ i, e h i → ¬ S i) :
    size (e h) ≤ 2 := by
  rw [← g.toLayout.two]
  exact size_mono fun i hi => ⟨g.top _ hi,all _ hi⟩

theorem Web.rest (g : Web e h b W S) (all : ∀ i, e h i → ¬ S i)
    (two : size (e h) = 2) : ∀ i, rest2 W S i → e h i := by
  intro i hi
  apply Classical.byContradiction
  intro no
  have a := drop_eq hi
  rw [g.toLayout.two] at a
  have u : size (e h) ≤ size (fun j => rest2 W S j ∧ j≠i) :=
    size_mono fun j hj => ⟨⟨g.top _ hj,all _ hj⟩,by grind⟩
  omega

theorem Web.target (g : Web e h b W S) (all : ∀ i, e h i → ¬ S i)
    (w : Wide e b W S m) (pos : 0 < size (e h)) :
    ∃ p, e h p ∧ (size (e h) = 2 → m+2 ≤ supply e W p) := by
  by_cases two : size (e h)=2
  · obtain ⟨p,hp,rich⟩ := w.choice
    exact ⟨p,g.rest all two p hp,fun _ => rich⟩
  obtain ⟨p,hp⟩ := pick pos
  exact ⟨p,hp,by grind⟩

def targets (e : Grid) (h b : Sq) (S : Sites) : Sites :=
  fun i => plus S b i ∨ e h i

theorem Web.bank (g : Web e h b W S) (all : ∀ i, e h i → ¬S i)
    (w : Wide e b W S m) (hp : e h p) (key : size (e h) = 2 → m+2 ≤ supply e W p)
    (time : n+1 ≤ m + size (e h)) :
    Bank (erase e h p) p b (plus W b) S (targets (erase e h p) h b S) n := by
  let F := erase e h p
  let L := targets F h b S
  have nb := g.nb
  have np := all _ hp
  have wp := g.top p hp
  have pb : p≠b := fun t => nb (t ▸ wp)
  have ph := g.toLayout.away (i:=p) (.inl wp)
  have cnt := g.last all
  have sub : ∀ i, L i → plus W b i := fun i hi =>
    hi.elim (g.toLayout.inside) (fun z => .inl (g.top i z.1))
  have supply1 (i : Sq) (vi : plus W b i) (T : Sites) :
      supply F T i = supply e T i := by
    have := g.toLayout.away vi
    apply size_eq;unfold F erase;grind
  have small (i : Sq) (vi : plus W b i) : m ≤ supply e S i + 1 :=
    Nat.le_trans (w.mid g.toLayout vi) (supply_plus e i b S)
  refine Bank.base (fun i hi => .inl hi) sub (fun i j hi he => g.direct all hi he.1)
    (fun he => g.bb he.1) (by simp [targets,plus,erase,np,pb]) ?_ ?_ ?_ ?_ ?_
  · intro i vi
    rw [supply1 i vi]
    have := small i vi
    omega
  · intro i vi
    rw [supply1 i vi]
    have := w.mid g.toLayout vi
    omega
  · intro i vi
    rw [supply1 i vi]
    by_cases two : size (e h)=2
    · have strong : supply e (without (plus W b) p) i ≤ supply e L i := by
        apply size_mono
        rintro j ⟨ij,wj,pj⟩
        refine ⟨ij,?_⟩
        rcases wj with ordinary|jb
        · by_cases good : S j
          · exact .inl (.inl good)
          exact .inr ⟨g.rest all two j ⟨ordinary,good⟩,fun t => pj t.2⟩
        exact .inl (.inr jb)
      have r := w.rich i vi
      have := supply_cut e i p (plus W b)
      change n ≤ supply e L i
      omega
    exact Nat.le_trans (show n ≤ m by omega)
      (Nat.le_trans (w.mid g.toLayout vi) (size_mono fun j hj => ⟨hj.1,.inl hj.2⟩))
  · intro i li
    have vi := sub i li
    have wide := w.rich i vi
    rw [← supply1 i vi] at wide
    exact Nat.le_trans (show n+1 ≤ m+2 by omega)
      (Nat.le_trans wide (size_mono fun j hj => hj.1))
  intro n2
  by_cases two : size (e h)=2
  · left
    rw [supply1 p (.inl wp)]
    have wide := key two
    have := supply_cut e p p W
    refine Nat.le_trans (show 2 ≤ supply e (without W p) p by omega) ?_
    apply size_mono
    rintro j ⟨slot,wj,pj⟩
    refine ⟨slot,?_,fun jb => nb (jb ▸ wj)⟩
    by_cases ok : S j
    · exact .inl (.inl ok)
    exact .inr ⟨g.rest all two j ⟨wj,ok⟩,fun t => pj t.2⟩
  right
  intro j vj
  rw [supply1 j vj]
  have := small j vj
  omega

theorem Web.pair (g : Web e h b W S) (ij : i≠j) :
    Web (both e i j) h b W S := by
  refine ⟨g.toLayout,g.sym.both i j,fun a q t => g.only a q t.1.1,
    fun a t => g.top a t.1.1,fun t => g.bb t.1.1,?_⟩
  intro a wa
  exact ⟨⟨g.loops _ wa,by grind⟩,by grind⟩

theorem Web.drop (g : Web e h b W S) (hp : e h p) :
    size (both e h p h) + 1 = size (e h) := by
  have ne := g.toLayout.away (i:=p) (.inl (g.top _ hp))
  have eq : both e h p h = without (e h) p := by funext i; simp [both,erase,without,Ne.symm ne]
  rw [eq]
  exact drop_eq hp

theorem Wide.keep (w : Wide e b W S m) (g : Layout h b W S) (p : Sq) :
    Wide (both e h p) b W S m := by
  have same (T : Sites) (nt : ¬T h) (i : Sq) (vi : plus W b i) :
      supply e T i = supply (both e h p) T i := by
    have := g.away vi
    apply size_eq
    unfold both erase
    grind
  constructor
  · intro i vi
    rw [← same _ (fun y => g.away y rfl) i vi]
    exact w.rich i vi
  obtain ⟨q,hq,r⟩ := w.choice
  exact ⟨q,hq,(same W g.nh q (.inl hq.1)) ▸ r⟩

theorem Web.empty (g : Web e h b W S) (w : Wide e b W S m)
    (time : n≤m) : Defend n e none (Soft S L) := by
  obtain ⟨a,sa⟩ := pick (S:=S) (by rw [g.four];decide)
  have wa := g.sub _ sa
  have room : n ≤ size (erase e a a a) := by
    have er : supply e (without (plus W b) a) a ≤ size (erase e a a a) :=
      size_mono fun _ h => ⟨h.1,fun e => h.2.2 e.2⟩
    have t := w.rich a (.inl wa)
    have loss := supply_cut e a a (plus W b)
    omega
  have pair : ∀ q, erase e a a a q ↔ erase e a a q a := by
    intro q
    have := g.sym a q
    unfold erase
    grind
  intro B reply
  have next := reply.2 _ _ (allows_free a) (g.loops a wa)
  obtain ⟨v,hv,cap⟩ := locked (by simp [erase]) pair room _ next
  exact ⟨v,hv,fun i ns => by rw [cap i (by grind)];simp⟩

theorem Web.finish (g : Web e h b W S) (all : ∀ i, e h i → ¬S i)
    (w : Wide e b W S m) (time : n ≤ m + size (e h)) :
    Defend n e (aim e h) (Soft S (targets e h b S)) := by
  induction n generalizing e with
  | zero =>
    exact fun _ reply => ⟨nilV,reply.1 rfl,.stop⟩
  | succ n ih =>
    by_cases pos : 0 < size (e h)
    · obtain ⟨p,hp,high⟩ := g.target all w pos
      have bank := g.bank (n:=n) all w hp high time
      have wp := g.top p hp
      have ph := g.toLayout.away (i:=p) (.inl wp)
      have np : ¬targets (erase e h p) h b S p := by
        have pb : p≠b := fun eq => g.nb (eq ▸ wp)
        simp [targets,plus,erase,all p hp,pb]
      have more (v : Profile) (s : Soft S (targets (erase e h p) h b S) v) :
          Soft S (targets e h b S) (add p v) := by
        intro i ni
        obtain ⟨once,no⟩ := s i ni
        by_cases ip : i=p
        · subst i
          simp [no np,targets,hp]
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
          (w.keep g.toLayout p) (by omega) _ next
        refine ⟨_,hv,more _ ?_⟩
        intro i ni
        obtain ⟨once,no⟩ := cap i ni
        refine ⟨once,fun nt => no ?_⟩
        intro z
        exact nt (z.imp_right (fun y => y.1))
      have vj := (g.only j p ((g.sym p j).mp x.1)).resolve_right jh
      obtain ⟨v,hv,cap⟩ := bank.route (.inr np) x vj _ next
      exact ⟨_,hv,more _ cap⟩
    have no : emptyRow e h := fun i y => pos (size_pos y)
    rw [aim_empty no]
    rw [size_zero no] at time
    exact g.empty w (by omega)

#print axioms Web.finish

end Guard
end
end UT3.Kernel
