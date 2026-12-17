import UT3.Kernel.Pivot

/-! At the last external return only a complete seven and some b-spokes remain. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical


def wheel (a b : Sq) (U : Sites) : Grid :=
  fun i j => (others a b i ∧ others a b j) ∨ (i=b ∧ U j) ∨ (j=b ∧ U i)

variable {a b c p : Sq} {U : Sites} {n : Nat} {A I : Prop} {P : Goal}

theorem rim_small (diff : different a b c) (sub : ∀ i, U i → outer a b c i)
    (small : size U ≤ 1) (line : through a b c) (time : n ≤ 7) :
    Secure n (wheel a b U) none (safePair a b A) := by
  obtain ⟨p,hp,only⟩ : ∃ p, outer a b c p ∧ ∀ i, U i → i=p := by
    by_cases pos : 0 < size U
    · obtain ⟨p,hp⟩ := pick pos
      exact ⟨p,sub _ hp,fun i hi => small_iff.mp small i p hi hp⟩
    · obtain ⟨p,hp⟩ := pick (S:=outer a b c) (by rw [num_outer diff]; decide)
      exact ⟨p,hp,fun _ hi => (pos (size_pos hi)).elim⟩
  have off : ¬ through a b p :=
    fun meet => hp.2 (small_iff.mp (one_third a b) p c meet line)
  have ok := noLine.three off
  let T := others a b
  let I := fun i => i=p
  have cnt : size T = 7 := num_others diff.1
  have ample (i : Sq) (hi : others a b i) : n ≤ supply (wheel a b U) T i := by
    refine Nat.le_trans (by omega : n ≤ size T) ?_
    exact size_mono fun j hj => ⟨.inl ⟨hi,hj⟩,hj⟩
  have h : Ample n (wheel a b U) T I := by
    constructor
    · omega
    · intro i hi
      have d := drop_eq hi
      obtain ⟨j,hj,ne⟩ := pick (S:=fun j => T j ∧ j≠i) (by omega)
      exact ⟨.inl ⟨hi,hi⟩,j,ne,.inl ⟨hi,hj⟩⟩
    · intro i
      by_cases hi : others a b i
      · exact .inl (ample _ hi)
      right
      intro j he
      have jp : j=p := by
        rcases he with hx|hx|hx
        · exact (hi hx.1).elim
        · exact only _ hx.2
        · exact (hi (sub _ hx.2).1).elim
      subst j
      exact ⟨rfl,ample p hp.1⟩
  intro B race
  obtain ⟨v,hv,x,cap⟩ := h.spread B race
  refine ⟨v,hv,ok.sub ?_⟩
  intro i hi
  rcases hi with h|h|h
  · exact Or.inl h.1
  · exact Or.inr (.inl h)
  · right; right
    apply Classical.byContradiction
    intro ne
    have le := (cap i ne).1
    have := h.2
    omega

theorem rim_wait (diff : different a b c) (sub : ∀ i, U i → outer a b c i)
    (small : size U ≤ 1) (line : through a b c) (time : n ≤ 7 + bit I) :
    Secure n (links (wheel a b U) a b I) (aim (links (wheel a b U) a b I) a)
      (safePair a b A) := by
  have ab := diff.1
  have na : ¬U a := fun z => (sub a z).1.1 rfl
  have dead : emptyRow (wheel a b U) a := by
    unfold emptyRow wheel others
    grind
  by_cases h : I
  · have eq : links (wheel a b U) a b I = edge (edge (wheel a b U) b a) a b := by
      apply grid_eq
      unfold links edge
      grind
    rw [eq]
    let z := wheel a b U
    have no1 : ¬ z b a := by unfold z wheel others; grind
    have no2 : ¬edge z b a a b := by
      have gone : ¬z a b := dead b
      unfold edge
      grind
    rw [bit_true h] at time
    intro B race
    cases n with
    | zero => exact ⟨nilV,race,safePair.zero _ _ _⟩
    | succ n =>
      have openA : edge (edge z b a) a b a b := Or.inr ⟨rfl,rfl⟩
      rw [aim_open openA] at race
      rcases race.at with stop|⟨j,hj,reply⟩
      · exact ⟨nilV,stop,safePair.zero _ _ _⟩
      have jb : j=b := by
        have nj := dead j
        unfold edge at hj
        grind
      subst j
      rw [remove_edge no2] at reply
      have jump := reply.here (r:=a) (.inr ⟨rfl,rfl⟩)
      rw [remove_edge no1,aim_empty dead] at jump
      obtain ⟨v,hv,ok⟩ := rim_small (A:=A) diff sub small line (by omega : n≤7) _ jump
      exact ⟨add a v,hv,ok.add (.inl rfl)⟩
  · have eq : links (wheel a b U) a b I = wheel a b U := by
      apply grid_eq
      simp [links,h]
    rw [bit_false h] at time
    rw [eq,aim_empty dead]
    exact rim_small diff sub small line time

theorem rim (diff : different a b c) (sub : ∀ i, U i → outer a b c i)
    (small : A → size U ≤ 1) (time : n ≤ 6+size U+bit I) :
    Defend n (edge (links (wheel a b U) a b I) c a)
      (aim (edge (links (wheel a b U) a b I) c a) c) (safePair a b A) := by
  have ab := diff.1
  have ac := diff.2.1
  have bc := diff.2.2
  have na : ¬U a := fun z => (sub _ z).1.1 rfl
  have nb : ¬U b := fun z => (sub _ z).1.2 rfl
  have nc : ¬U c := fun z => (sub _ z).2 rfl
  by_cases danger : A ∧ through a b c
  · intro B reply
    have no : ¬links (wheel a b U) a b I c a := by
      unfold links wheel others
      grind
    have start := reply.here (r:=a) (Or.inr ⟨rfl,rfl⟩)
    rw [remove_edge no] at start
    have s := small danger.1
    exact rim_wait diff sub s danger.2 (by omega) B start
  have ok : noLine (allowed a b c A) := by
    by_cases aok : A
    · exact (noLine.three (a:=a) (b:=b) (c:=c) (fun t => danger ⟨aok,t⟩)).sub
        (by unfold allowed trio; grind)
    · exact (noLine.pair b c).sub (by unfold allowed pair; grind)
  let e := erase (wheel a b U) c c
  have core : Arena e a b c := by
    apply Arena.make diff
    · unfold Sym e erase wheel
      grind
    · unfold emptyRow e erase wheel others
      grind
    · unfold e erase wheel others
      grind
    · simp [e,erase]
    · intro i j hi hj
      exact ⟨.inl ⟨hi.1,hj.1⟩,fun h => hi.2 h.1⟩
  have missing : ¬e b c := by
    unfold e erase wheel others
    grind
  have count : outlay e a b c = size U + 6 := by
    rw [core.tickets]
    have row : size (e b) = size U := by
      apply size_eq
      unfold e erase wheel others
      grind
    have rest' : supply e (outer a b c) c = size (outer a b c) := by
      apply size_eq
      unfold e erase wheel outer others
      grind
    rw [row,rest',core.six]
  have eq : edge (links (wheel a b U) a b I) c a =
      edge (edge (links e a b I) c a) c c := by
    apply grid_eq
    unfold edge links e erase wheel others
    grind
  rw [eq]
  exact diversion core missing (by omega) ok

end
end UT3.Kernel
