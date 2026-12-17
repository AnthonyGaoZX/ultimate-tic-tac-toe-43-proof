import UT3.Kernel.FinalGrid

/-! If a dangerous third label has a return, it must be the first of at least two. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Center
open Prefix

variable {a b c d f i j k p q r : Sq} {m n : Nat} {T I W P M U S D : Sites} {v : Profile}
    {e w : Grid} {g : Option Sq} {B : Goal} {u : Board} {path : List Sq}


structure Shield (e : Grid) (a b f : Sq) (C : Sites) : Prop where
  twin : Twin e a b f False
  lead : ∀ i, fromZ e a b a i → ¬C i →
    f=b ∧ 1 < size (fromZ e a b a) ∧ ∀ z, others a b z → e b z → ¬e z b → z=i

theorem Shield.inside (s : Shield e a b f C) (pair : e a b) :
    Shield (both e a b) a b f C ∧ credit (both e a b) a b + 1 = credit e a b := by
  have ab := s.twin.ne
  obtain ⟨next,cost⟩ := s.twin.inside pair
  have same : fromZ (both e a b) a b a = fromZ e a b a := by
    funext i
    apply propext
    unfold fromZ both erase others
    grind
  refine ⟨⟨next,?_⟩,cost⟩
  rw [same]
  intro i hi marked
  obtain ⟨eq,many,only⟩ := s.lead i hi marked
  refine ⟨eq,many,?_⟩
  intro z hz openB miss
  exact only z hz openB.1.1 (fun v => miss ⟨⟨v,fun h => hz.1 h.1⟩,fun h => hz.2 h.1⟩)

theorem Shield.outer_step {g : Sq} (s : Shield e a b f C) (z : others a b c)
    (used : e f c) (back : e c g) (atG : g=a ∨ g=b)
    (priority : e c b → g=b) (notLast : g=a → 1 < size (fromZ e a b a)) :
    Shield (turn e f c g) a b g C ∧ credit (turn e f c g) a b + 1 = credit e a b := by
  have ab := s.twin.ne
  have atF := s.twin.atF
  obtain ⟨next,cost⟩ := s.twin.outer_step z used back atG priority notLast
  refine ⟨⟨next,?_⟩,cost⟩
  intro i hi marked
  obtain ⟨eq,many,only⟩ := s.lead i ⟨hi.1,hi.2.1.1⟩ marked
  subst f
  have gb : g=b := by
    apply Classical.byContradiction
    intro ng
    have ci := only c z used (fun v => ng (priority v))
    exact hi.2.2 ⟨ci.symm,(atG.resolve_right ng).symm⟩
  have count := count_turn_in (p:=a) atF z back
  rw [bit_false (show g≠a by grind)] at count
  refine ⟨gb,by omega,?_⟩
  intro y hy openB miss
  have yc : y≠c := fun eq => openB.1.2 ⟨rfl,eq⟩
  exact only y hy openB.1.1 (fun v => miss ⟨⟨v,fun m => hy.2 m.1⟩,fun m => yc m.1⟩)

theorem Shield.holds (s : Shield e a b f C) (danger : ∀ i, through a b i → ¬ C i) (time : n ≤ credit e a b) :
    Secure n e (some f) (safePair a b True) := by
  induction n generalizing e f with
  | zero => exact fun _ play => ⟨nilV,play,safePair.zero a b True⟩
  | succ n ih =>
    intro P play
    rcases play.at with stop|⟨z,hz,O⟩
    · exact ⟨nilV,stop,safePair.zero _ _ _⟩
    have atF := s.twin.atF
    have ne := s.twin.ne
    have claim (w : Grid) (g : Sq) (inv : Shield w a b g C)
        (cost : credit w a b + 1 = credit e a b)
        (again : Race n w (aim w g) (shift P f)) :
        ∃ v, P v ∧ safePair a b True v := by
      obtain ⟨x,hx⟩ := inv.twin.open
      rw [aim_open hx] at again
      obtain ⟨v,hv,ok⟩ := ih inv (by omega) _ again
      exact ⟨add f v,hv,ok.add atF⟩
    by_cases outer : others a b z
    · have proceed (g : Sq) (hg : e z g) (gB : g=a ∨ g=b)
          (pr : e z b → g=b) (remain : g=a → 1 < size (fromZ e a b a)) :
          ∃ v, P v ∧ safePair a b True v := by
        obtain ⟨inv,cost⟩ := s.outer_step outer hz hg gB pr remain
        exact claim _ _ inv cost (O.here ⟨hg,by unfold others at outer; grind⟩)
      by_cases back : e z b
      · exact proceed b back (.inr rfl) (by simp) (by grind)
      by_cases last : size (fromZ e a b a) ≤ 1
      · obtain ⟨v,hv,ok⟩ := nonkey s.twin outer hz back last (fun m =>
            Nat.not_lt_of_le last (s.lead z ⟨outer,(s.twin.returnable outer hz).resolve_left back⟩
              (danger z m)).2.1) time _ O
        exact ⟨add f v,hv,ok.add atF⟩
      exact proceed a ((s.twin.returnable outer hz).resolve_left back) (.inl rfl)
        (by grind) (by omega)
    have aa := s.twin.aa
    have bb := s.twin.bb
    have link := s.twin.internal
    unfold others at outer
    have eab : e a b := by grind
    have eba : e b a := link.mp eab
    obtain ⟨inv,cost⟩ := s.inside eab
    rcases atF with u|u
    · subst f
      have : z=b := by grind
      subst z
      exact claim _ _ inv cost (O.here ⟨eba,by grind⟩)
    · subst f
      have : z=a := by grind
      subst z
      have flip : both e a b = both e b a := by
        apply grid_eq
        unfold both erase
        grind
      rw [flip] at inv cost
      exact claim _ _ inv cost (O.here ⟨eab,by grind⟩)

theorem clearedKey (s : Twin e a b f False) (col : through a b k) (gone : ¬e k a)
    (limit : n≤credit e a b) : Secure n e (some f) (safePair a b True) := by
  have h : Shield e a b f (fun i => i≠k) :=
    ⟨s, by intro i hi ne; have := hi.2; grind⟩
  exact h.holds (fun i ok ne => ne (small_iff.mp (one_third a b) i k ok col)) limit

theorem earlyKey (ab : a≠b) (pa : ¬P a) (pj : ¬P j) (ja : j≠a)
    (jb : j≠b) (col : through a b k) (seen : P k ∨ k=j) (cap : size P ≤ 5)
    (time : n+size P≤20) :
    Defend n (away a P j b) (aim (away a P j b) b) (safePair a b True) := by
  obtain ⟨s,cost⟩ := away_ok (A:=False) ab pa pj ja (by grind) (by simp) (.inr ⟨jb,rfl⟩)
  let e := after a P j b b
  have shield : Shield e a b b (fun i => i≠k) := by
    refine ⟨s,?_⟩
    intro i hi neq
    have ik : i=k := by grind
    have pk : ¬P k := by
      have a1 := hi.2
      unfold e after away erase track at a1
      grind
    have eq := seen.resolve_left pk
    have more := diff_bound (others a b) P
    rw [num_others ab] at more
    have cover : size (fun i => others a b i ∧ ¬P i) ≤ size (fromZ e a b a) := by
      apply size_mono
      unfold fromZ e after away erase track others
      grind
    refine ⟨rfl,by omega,?_⟩
    unfold e after away erase track others
    grind
  intro B O
  have move : away a P j b b b := by unfold away erase track; grind
  have next := O.next move s.open
  exact shield.holds (fun i ok ne => ne (small_iff.mp (one_third a b) i k ok col))
    (by unfold e;omega) B next

#print axioms earlyKey

end Center
end
end UT3.Kernel
