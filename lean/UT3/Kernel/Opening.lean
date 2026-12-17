import UT3.Kernel.Deviation

/-! From O's third exit to the full initial field. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical


def Prior (a : Sq) (P : Sites) (v : Profile) :=
  noLine (fun i => i≠a ∧ 2 ≤ v i ∧ (¬P i → 3 ≤ v i))

def Hit (a b : Sq) (v : Profile) :=
  noLine (fun i => i=b ∨ (others a b i ∧ 2 ≤ v i))

def expand (P : Sites) (j : Sq) : Sites := fun i => P i ∨ i=j

variable {a b c j k : Sq} {P : Sites} {n : Nat} {v : Profile} {B : Goal}

theorem Prior.stop (a : Sq) (P : Sites) : Prior a P nilV :=
  (noLine.pair a 4).sub (by simp [nilV])

theorem Prior.back (h : Prior a (expand P j) v) (nj : ¬P j) :
    Prior a P (add j v) := by
  apply noLine.sub h
  unfold add expand
  intro i
  by_cases ij : i=j <;> simp [ij] <;> grind

theorem Prior.fromAway (h : safePair a b False v) (nj : ¬P j) :
    Prior a P (add j v) := by
  apply noLine.sub h
  unfold add others
  intro i
  by_cases ij : i=j <;> simp [ij] <;> grind

theorem Prior.fromMiddle (h : Mid a b (others a b) v) (nb : ¬P b) :
    Prior a P (add b v) := by
  apply noLine.sub h
  unfold add others
  intro i
  by_cases ib : i=b <;> simp [ib] <;> grind

theorem Prior.fromLast (h : Hit a b v) : Prior a P (add b v) := by
  apply noLine.sub h
  unfold add others
  intro i
  by_cases ib : i=b <;> simp [ib] <;> grind

theorem track_next (a : Sq) (P : Sites) (j x : Sq) :
    erase (erase (track a P j) j a) a x = track a (expand P j) x := by
  apply grid_eq
  unfold erase track expand
  grind

theorem ample_clique {T : Sites} (h : size T = 7) (time : n≤7) :
    Ample n (clique T) T (fun _ => False) := by
  constructor
  · omega
  · intro p hp
    have d := drop_eq hp
    obtain ⟨q,hq,ne⟩ := pick (S:=fun i => T i ∧ i≠p) (by omega)
    exact ⟨⟨hp,hp⟩,q,ne,hp,hq⟩
  · intro i
    by_cases hi : T i
    · left
      have eq : supply (clique T) T i = size T := by
        apply size_eq
        simp [clique,hi]
      omega
    · right
      exact fun _ e => (hi e.1).elim

/-- X goes back to a full a on move 17. -/
theorem last_back (ab : a≠b) (time : n≤13) :
    Defend n (edge (wheel a b (others a b)) b b) none (Hit a b) := by
  let Z := others a b
  let e := wheel a b Z
  have num : size Z = 7 := num_others ab
  have used : ¬e b b := by simp [e,wheel,Z,others]
  have sym : ∀ i, e b i ↔ e i b := by unfold e wheel; grind
  have len : size (e b) = 7 := by
    have eq : e b = Z := by funext i; apply propext; simp [e,wheel,Z,others]
    rw [eq,num]
  intro P O
  have play := O.2 b b (allows_free _) (.inr ⟨rfl,rfl⟩)
  rw [remove_edge used] at play
  rcases lock used sym play with ⟨v,hv,alone⟩|⟨_,tail⟩
  · refine ⟨v,hv,(noLine.pair a b).sub ?_⟩
    intro i hi
    by_cases eq : i=b
    · exact Or.inr eq
    have := alone i eq
    unfold pair
    grind
  have eq : strip e b = clique Z := by
    apply grid_eq
    unfold strip e wheel clique Z others
    grind
  rw [len,eq] at tail
  obtain ⟨v,hv,x,cap⟩ := (ample_clique (n:=n-7) num (by omega)).spread _ tail
  refine ⟨inc b 7 v,hv,(noLine.pair a b).sub ?_⟩
  intro i hi
  by_cases ib : i=b
  · exact Or.inr ib
  have small := (cap i (by simp)).1
  rw [inc_other ib] at hi
  unfold pair
  grind

theorem last_start (ab : a≠b) (centre : a=4 ∨ b=4) :
    Secure 13 (track a (others a b) b) (some b) (Prior a (others a b)) := by
  intro B play
  rcases play.at with stop|⟨k,_,O⟩
  · exact ⟨nilV,stop,Prior.stop _ _⟩
  by_cases kb : k=b
  · subst k
    have eq : erase (track a (others a b) b) b b = circle a b (others a b) := by
      apply grid_eq
      unfold track erase circle wheel edge others
      grind
    rw [eq] at O
    obtain ⟨v,hv,h⟩ := round ab centre (U:=others a b) (fun _ r => r)
      (n:=12) (by rw [num_others ab]) _ O
    exact ⟨add b v,hv,Prior.fromMiddle h (by simp [others])⟩
  by_cases ka : k=a
  · subst k
    have eq : erase (track a (others a b) b) b a = edge (wheel a b (others a b)) b b := by
      apply grid_eq
      unfold track erase wheel edge others
      grind
    have dead : emptyRow (edge (wheel a b (others a b)) b b) a := by
      unfold emptyRow edge wheel others
      grind
    rw [eq,aim_empty dead] at O
    obtain ⟨v,hv,h⟩ := last_back (n:=12) ab (by decide) _ O
    exact ⟨add b v,hv,Prior.fromLast h⟩
  have defend := deviation (n:=12) (A:=False) (P:=others a b) (j:=b)
    (Ne.symm ka) (by simp [others]) (by simp [others]) (Ne.symm ab)
    (by grind) (by simp) (by rw [num_others ab]; decide)
  obtain ⟨v,hv,h⟩ := defend _ O
  exact ⟨add b v,hv,Prior.fromAway h (by simp [others])⟩

def Reserved (a b j : Sq) (P : Sites) : Prop :=
  (∀ i, P i → others a b i) ∧ j≠a ∧ ¬P j ∧ (j=b → P=others a b)

theorem choose_next (ab : a≠b) (sub : ∀ i, P i → others a b i) :
    ∃ k, Reserved a b k P := by
  by_cases done : P = others a b
  · subst P
    exact ⟨b,fun _ h => h,Ne.symm ab,by simp [others],fun _ => rfl⟩
  obtain ⟨k,hi,nk⟩ : ∃ k, others a b k ∧ ¬P k := by
    apply Classical.byContradiction
    intro no
    apply done
    funext k
    apply propext
    exact ⟨sub k,fun hk => Classical.byContradiction fun z => no ⟨k,hk,z⟩⟩
  exact ⟨k,sub,hi.1,nk,fun eq => (hi.2 eq).elim⟩

theorem after_three (ab : a≠b) (centre : a=4 ∨ b=4)
    (res : Reserved a b j P) (time : n+size P = 20) :
    Secure n (track a P j) (some j) (Prior a P) := by
  induction n generalizing j P with
  | zero => exact fun _ play => ⟨nilV,play,Prior.stop _ _⟩
  | succ n ih =>
    obtain ⟨sub,ja,pj,late⟩ := res
    by_cases jb : j=b
    · have eq := late jb
      subst j P
      rw [num_others ab] at time
      have : n=12 := by omega
      subst n
      exact last_start ab centre
    have tm := insert_eq (S:=P) (p:=j) pj
    have sub' : ∀ i, expand P j i → others a b i := by
      unfold expand; intro i hi
      rcases hi with h|rfl
      · exact sub i h
      · exact ⟨ja,jb⟩
    have t : n+size (expand P j) = 20 := by unfold expand; omega
    have lt : size P < 7 := by
      have := size_mono sub'
      rw [num_others ab] at this
      unfold expand at this
      omega
    intro B play
    rcases play.at with stop|⟨c,_,O⟩
    · exact ⟨nilV,stop,Prior.stop _ _⟩
    by_cases ca : c=a
    · subst c
      obtain ⟨k,ok⟩ := choose_next ab sub'
      have ka := ok.2.1
      have nk := ok.2.2.1
      have pk : ¬P k := fun h => nk (.inl h)
      have kj : k≠j := fun h => nk (.inr h)
      have leg : erase (track a P j) j a a k := by unfold erase track; grind
      have next := O.here leg
      have openK : track a (expand P j) k k k := by simp [track,ka]
      rw [track_next,aim_open openK] at next
      obtain ⟨v,hv,h⟩ := ih ok t _ next
      exact ⟨add j v,hv,h.back pj⟩
    have pa : ¬ P a := fun h => (sub a h).1 rfl
    have ok := deviation (n:=n) (A:=False) (Ne.symm ca) pa pj ja
      (fun _ => lt) (by simp) (by omega)
    obtain ⟨v,hv,h⟩ := ok _ O
    exact ⟨add j v,hv,Prior.fromAway h pj⟩

end
end UT3.Kernel
