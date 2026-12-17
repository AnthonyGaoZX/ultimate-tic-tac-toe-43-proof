import UT3.Kernel.Reserve

/-! The exceptional outer field starts without an X mark. It cannot be captured with two visits. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Rim

variable {a b c d f i j k p q : Sq} {m n : Nat} {U Z T P C : Sites} {v : Profile}
    {e w : Grid} {g : Option Sq} {B : Goal}


def Delay (a b : Sq) (C : Sites) (v : Profile) : Prop :=
  noLine (fun i => i=a ∨ i=b ∨ others a b i ∧ 2 ≤ v i ∧ (C i → 3 ≤ v i))

theorem Delay.stop (a b : Sq) (C : Sites) : Delay a b C nilV :=
  (noLine.pair a b).sub (by unfold pair nilV; grind)

theorem Delay.add (h : Delay a b C v) (atF : f=a ∨ f=b) :
    Delay a b C (UT3.Kernel.add f v) := by
  apply noLine.sub h
  intro i
  unfold UT3.Kernel.add others
  split <;> grind

theorem Delay.weak (h : safePair a b True v) : Delay a b C v :=
  noLine.sub h (by grind)

theorem Delay.spare (h : Spare (others a b) v) (cold : C c) (col : through a b c) :
    Delay a b C v := by
  obtain ⟨p,cap⟩ := h
  by_cases pc : through a b p
  · have eq := small_iff.mp (one_third a b) _ _ pc col
    subst p
    apply (noLine.pair a b).sub
    intro i hi
    have bound := cap i
    have := bit_le (others a b i)
    unfold pair
    by_cases ic : i=c
    · rw [bit_true ic] at bound
      grind
    rw [bit_false ic] at bound
    grind
  apply (noLine.three pc).sub
  intro i hi
  have bound := cap i
  have := bit_le (others a b i)
  unfold trio
  by_cases ip : i=p
  · exact .inr (.inr ip)
  rw [bit_false ip] at bound
  grind

theorem newPool (ab : a≠b) (sub : ∀ i, U i → others a b i) :
    Pool (wheel a b U) b (others a b) (without (others a b) p) := by
  have nb : ¬U b := fun t => (sub _ t).2 rfl
  refine ⟨num_others ab,by simp [others],by simp [wheel,others,nb],?_,fun i hi => hi.1,
    fun i j t z => ⟨.inl ⟨t.1,z⟩,.inl ⟨z,t.1⟩⟩,?_,?_⟩
  · intro i j h
    unfold wheel at h
    grind
  · unfold wheel; grind
  apply size_eq
  unfold wheel
  grind

theorem wheel8 (ab : a≠b) (sub : ∀ i, U i → others a b i)
    (cold : C c) (col : through a b c) (enough : n≤8) (time : n≤6+size U) :
    Secure n (wheel a b U) none (Delay a b C) := by
  intro B play
  cases n with
  | zero => exact ⟨nilV,play,Delay.stop _ _ _⟩
  | succ n =>
    rcases play.open with stop|⟨i,j,_,ij,rest⟩
    · exact ⟨nilV,stop,Delay.stop _ _ _⟩
    have X : Race (n+1) (wheel a b U) (some i) B :=
      .inr ⟨i,j,by simp,ij,rest⟩
    have num := num_others ab
    by_cases ib : i=b
    · subst i
      have nb : ¬U b := fun t => (sub _ t).2 rfl
      have body : wheel a b U b = U := by funext p; simp [wheel,others,nb]
      have mirror : ∀ i, wheel a b U b i ↔ wheel a b U i b := by unfold wheel; grind
      have no : ¬wheel a b U b b := by rw [body]; exact nb
      rw [←aim_open ij] at X
      rcases lock no mirror X with ⟨v,hv,alone⟩|⟨_,tail⟩
      · refine ⟨v,hv,(noLine.pair a b).sub ?_⟩
        intro p hi
        by_cases pb : p=b
        · exact .inr pb
        have := alone p pb
        unfold pair
        grind
      have stripB : strip (wheel a b U) b = clique (others a b) := by
        apply grid_eq
        unfold strip wheel clique others
        grind
      rw [stripB,body] at tail
      obtain ⟨v,hv,i,cap⟩ := (ample_clique (n:=n+1-size U) num (by omega)).spread _ tail
      refine ⟨inc b (size U) v,hv,(noLine.pair a b).sub ?_⟩
      intro p hi
      by_cases pb : p=b
      · exact .inr pb
      rw [inc_other pb] at hi
      have := (cap p (by simp)).1
      unfold pair
      grind
    have oi : others a b i := by unfold wheel at ij; grind
    have drop := Attack.drop oi
    rw [num] at drop
    have left : ∃ q r, q≠i ∧ wheel a b U q r := by
      obtain ⟨q,hq,ne⟩ := pick (S:=without (others a b) i) (by omega)
      exact ⟨q,q,ne,.inl ⟨hq,hq⟩⟩
    obtain ⟨v,hv,ok⟩ := (newPool (p:=i) ab sub).eight (n:=n+1) oi
      (fun w => w.2 rfl) left (by omega) _ X
    have eq : expand (without (others a b) i) i = others a b := by
      funext q
      apply propext
      unfold expand without
      grind
    rw [eq] at ok
    exact ⟨v,hv,Delay.spare ok cold col⟩

variable {I : Prop}

theorem wait8 (diff : different a b c) (sub : ∀ i, U i → outer a b c i)
    (small : size U ≤ 2) (cold : C c) (line : through a b c) (time : n ≤ 6 + size U + bit I) :
    Secure n (links (wheel a b U) a b I) (aim (links (wheel a b U) a b I) a)
      (Delay a b C) := by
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
    | zero => exact ⟨nilV,race,Delay.stop _ _ _⟩
    | succ n =>
      have openA : edge (edge z b a) a b a b := Or.inr ⟨rfl,rfl⟩
      rw [aim_open openA] at race
      rcases race.at with stop|⟨j,hj,reply⟩
      · exact ⟨nilV,stop,Delay.stop _ _ _⟩
      have jb : j=b := by
        have nj := dead j
        unfold edge at hj
        grind
      subst j
      rw [remove_edge no2] at reply
      have jump := reply.here (r:=a) (.inr ⟨rfl,rfl⟩)
      rw [remove_edge no1,aim_empty dead] at jump
      obtain ⟨v,hv,ok⟩ := wheel8 diff.1 (fun i h => (sub i h).1) cold line (by omega : n≤8) (by omega) _ jump
      exact ⟨add a v,hv,ok.add (.inl rfl)⟩
  · have eq : links (wheel a b U) a b I = wheel a b U := by
      apply grid_eq
      simp [links,h]
    rw [bit_false h] at time
    rw [eq,aim_empty dead]
    exact wheel8 diff.1 (fun i h => (sub i h).1) cold line (by omega) (by omega)

theorem reserve (diff : different a b c) (sub : ∀ i, U i → outer a b c i)
    (small : size U ≤ 2) (cold : C c) (time : n ≤ 6+size U+bit I) :
    Defend n (edge (links (wheel a b U) a b I) c a)
      (aim (edge (links (wheel a b U) a b I) c a) c) (Delay a b C) := by
  have ab := diff.1
  have ac := diff.2.1
  have bc := diff.2.2
  have na : ¬U a := fun z => (sub _ z).1.1 rfl
  have nb : ¬U b := fun z => (sub _ z).1.2 rfl
  have nc : ¬U c := fun z => (sub _ z).2 rfl
  by_cases danger : through a b c
  · intro B reply
    have no : ¬links (wheel a b U) a b I c a := by
      unfold links wheel others
      grind
    have start := reply.here (r:=a) (Or.inr ⟨rfl,rfl⟩)
    rw [remove_edge no] at start
    exact wait8 diff sub small cold danger time B start
  have ok : noLine (allowed a b c True) :=
    (noLine.three danger).sub (by unfold allowed trio; grind)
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
  intro B play
  obtain ⟨v,hv,vv⟩ := diversion core missing (n:=n) (I:=I) (by omega) ok _ play
  exact ⟨v,hv,Delay.weak vv⟩

end Rim
end
end UT3.Kernel
