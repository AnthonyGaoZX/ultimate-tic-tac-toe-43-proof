import UT3.Kernel.RimEight

/-! Before the first possible return to row a, any marked row with an open return is unique. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Rim

variable {a b c d f i j k p q : Sq} {m n : Nat} {U Z T P C : Sites} {v : Profile}
    {e w : Grid} {g : Option Sq} {B : Goal}


structure Early (e : Grid) (a b f : Sq) (C : Sites) : Prop where
  twin : Twin e a b f False
  cap : size (extra e a b) ≤ 2
  lead : ∀ i, fromZ e a b a i → ¬C i →
    f=b ∧ 1 < size (fromZ e a b a) ∧ ∀ z, others a b z → e b z → ¬e z b → z=i

theorem Early.inside (s : Early e a b f C) (pair : e a b) :
    Early (both e a b) a b f C ∧ credit (both e a b) a b + 1 = credit e a b := by
  have ab := s.twin.ne
  obtain ⟨next,cost⟩ := s.twin.inside pair
  have same : fromZ (both e a b) a b a = fromZ e a b a := by
    funext i
    apply propext
    unfold fromZ both erase others
    grind
  have cap : size (extra (both e a b) a b) ≤ size (extra e a b) := by
    apply size_mono
    unfold extra fromZ both erase others
    grind
  refine ⟨⟨next,Nat.le_trans cap s.cap,?_⟩,cost⟩
  rw [same]
  intro i hi marked
  obtain ⟨eq,many,only⟩ := s.lead i hi marked
  refine ⟨eq,many,?_⟩
  intro z hz openB miss
  exact only z hz openB.1.1 (fun v => miss ⟨⟨v,fun h => hz.1 h.1⟩,fun h => hz.2 h.1⟩)

theorem Early.outer_step {g : Sq} (s : Early e a b f C) (z : others a b c)
    (used : e f c) (back : e c g) (atG : g=a ∨ g=b)
    (priority : e c b → g=b) (notLast : g=a → 1 < size (fromZ e a b a)) :
    Early (turn e f c g) a b g C ∧ credit (turn e f c g) a b + 1 = credit e a b := by
  have ab := s.twin.ne
  have atF := s.twin.atF
  obtain ⟨next,cost⟩ := s.twin.outer_step z used back atG priority notLast
  have cap : size (extra (turn e f c g) a b) ≤ size (extra e a b) := by
    apply size_mono
    unfold extra fromZ turn erase others
    grind
  refine ⟨⟨next,Nat.le_trans cap s.cap,?_⟩,cost⟩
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

theorem outset {g : Sq} (ab : a≠b) (pa : ¬P a) (pj : ¬P j) (ja : j≠a)
    (le : size P ≤ 2) (dest : (j=b ∧ g=a) ∨ (j≠b ∧ g=b)) :
    Early (after a P j b g) a b g (fun i => ¬P i ∧ i≠j) ∧
    credit (after a P j b g) a b + size P = 20 := by
  obtain ⟨s,t⟩ := away_ok (A:=False) ab pa pj ja (by omega) (by simp) dest
  let e := after a P j b g
  have fromA (i : Sq) (hi : others a b i) : e i a ↔ ¬P i := by
    unfold e after away erase track
    unfold others at hi
    grind
  have fromB (i : Sq) (hi : others a b i) : e i b ↔ i≠j := by
    unfold e after away erase track
    unfold others at hi
    grind
  refine ⟨⟨s,?_,?_⟩,t⟩
  · apply Nat.le_trans _ le
    apply size_mono
    intro i hi
    exact Classical.byContradiction fun h => hi.2 ((fromA _ hi.1.1).mpr h)
  intro i hi hot
  have empty := (fromA i hi.1).mp hi.2
  have ij : i=j := by grind
  have jb := hi.1.2
  have many : 1 < size (fromZ e a b a) := by
    have bound := diff_bound (others a b) P
    rw [num_others ab] at bound
    have eq : size (fun q => others a b q ∧ ¬P q) = size (fromZ e a b a) := by
      apply size_eq
      unfold fromZ
      grind
    omega
  exact ⟨by grind,many,fun z hz _ miss => by have := fromB z hz; grind⟩

theorem Early.final (h : Early e a b f C) (z : others a b c)
    (used : e f c) (cb : ¬e c b) (one : size (fromZ e a b a) ≤ 1)
    (time : n+1 ≤ credit e a b) :
    Defend n (erase e f c) (aim (erase e f c) c) (Delay a b C) := by
  have s := h.twin
  have ca := (s.returnable z used).resolve_left cb
  have diff : different a b c := ⟨s.ne,Ne.symm z.1,Ne.symm z.2⟩
  have atF := s.atF
  have ab := s.ne
  have ac := z.1
  have bc := z.2
  let U := fromZ e a b b
  have sub : ∀ i, U i → outer a b c i := fun i h =>
    ⟨h.1,fun eq => cb (eq ▸ h.2)⟩
  have single (i : Sq) (hi : others a b i) : e i a ↔ i=c := by
    exact ⟨fun h => small_iff.mp one i c ⟨hi,h⟩ ⟨z,ca⟩, fun eq => eq.symm ▸ ca⟩
  have cold : C c := Classical.byContradiction fun bad =>
    Nat.not_lt_of_le one (h.lead c ⟨z,ca⟩ bad).2.1
  have small : size U ≤ 2 := by
    apply Nat.le_trans _ h.cap
    apply size_mono
    intro i hi
    exact ⟨hi,fun h => (sub _ hi).2 ((single _ hi.1).mp h)⟩
  have no_out (i : Sq) (hi : others a b i) (eh : e a i) : f=a ∧ i=c := by
    have path := s.path
    have pos := size_pos (S:=intoZ e a b a) (p:=i) ⟨hi,eh⟩
    have active : f=a := by
      rcases atF with h|h
      · exact h
      · rw [bit_true h] at path
        omega
    have unit : size (intoZ e a b a) ≤ 1 := by omega
    have hc : intoZ e a b a c := ⟨z,by rw [← active]; exact used⟩
    exact ⟨active,small_iff.mp unit i c ⟨hi,eh⟩ hc⟩
  have rem_a (i : Sq) (hi : others a b i) : ¬ erase e f c a i := by
    rintro ⟨h,k⟩
    obtain ⟨x,y⟩ := no_out _ hi h
    exact k ⟨x.symm,y⟩
  have rem_b (i : Sq) (hi : others a b i) : erase e f c b i ↔ U i := by
    have bal := s.matchZ i hi
    have eq := single i hi
    have no := no_out i hi
    change (e b i ∧ ¬ (b=f ∧ i=c)) ↔ others a b i ∧ e i b
    by_cases ic : i=c
    · subst i
      rcases atF with af|bf
      · rw [af] at used
        simp [used,ca,cb] at bal
        by_cases x : e b c <;> simp [x] at bal <;> grind
      · grind
    have gone : ¬e a i := fun (h : e a i) => ic (no h).2
    have gone2 : ¬e i a := fun (h : e i a) => ic (eq.mp h)
    simp [gone,gone2] at bal
    by_cases p : e b i <;> by_cases q : e i b <;> simp [p,q] at bal <;> grind
  have eq : erase e f c = edge (links (wheel a b U) a b (e a b)) c a := by
    have na : ¬ U a := fun h => h.1.1 rfl
    have nb : ¬ U b := fun h => h.1.2 rfl
    have aa := s.aa
    have bb := s.bb
    have ba := s.internal
    apply grid_eq
    intro i j
    by_cases ia : i=a
    · subst i
      have h := rem_a j
      unfold edge links wheel
      unfold erase others at *
      grind
    by_cases ib : i=b
    · subst i
      have h := rem_b j
      unfold edge links wheel
      unfold erase others at *
      grind
    have hi : others a b i := ⟨ia,ib⟩
    have ii := single i hi
    have fr := s.free i j hi
    have ui : U i ↔ e i b := ⟨fun h => h.2,fun q => ⟨hi,q⟩⟩
    unfold edge links wheel erase
    unfold others at *
    grind
  rw [eq]
  apply reserve diff sub small cold
  unfold credit at time
  unfold U
  omega

theorem Early.holds (s : Early e a b f C) (time : n ≤ credit e a b) :
    Secure n e (some f) (Delay a b C) := by
  induction n generalizing e f with
  | zero => exact fun _ play => ⟨nilV,play,Delay.stop a b C⟩
  | succ n ih =>
    intro P play
    rcases play.at with stop|⟨z,hz,O⟩
    · exact ⟨nilV,stop,Delay.stop _ _ _⟩
    have atF := s.twin.atF
    have ne := s.twin.ne
    have claim (w : Grid) (g : Sq) (inv : Early w a b g C)
        (cost : credit w a b + 1 = credit e a b)
        (again : Race n w (aim w g) (shift P f)) :
        ∃ v, P v ∧ Delay a b C v := by
      obtain ⟨x,hx⟩ := inv.twin.open
      rw [aim_open hx] at again
      obtain ⟨v,hv,ok⟩ := ih inv (by omega) _ again
      exact ⟨add f v,hv,ok.add atF⟩
    by_cases outer : others a b z
    · have proceed (g : Sq) (hg : e z g) (gB : g=a ∨ g=b)
          (pr : e z b → g=b) (remain : g=a → 1 < size (fromZ e a b a)) :
          ∃ v, P v ∧ Delay a b C v := by
        obtain ⟨inv,cost⟩ := s.outer_step outer hz hg gB pr remain
        exact claim _ _ inv cost (O.here ⟨hg,by unfold others at outer; grind⟩)
      by_cases back : e z b
      · exact proceed b back (.inr rfl) (by simp) (by grind)
      by_cases last : size (fromZ e a b a) ≤ 1
      · obtain ⟨v,hv,ok⟩ := s.final outer hz back last time _ O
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

theorem depart (ab : a≠b) (pa : ¬P a) (pj : ¬P j) (ja : j≠a)
    (le : size P ≤ 2) (time : n+size P ≤ 20) :
    Defend n (away a P j b) (aim (away a P j b) b)
      (Delay a b (fun i => ¬P i ∧ i≠j)) := by
  let g := if j=b then a else b
  have dest : j=b ∧ g=a ∨ j≠b ∧ g=b := by unfold g; split <;> grind
  obtain ⟨s,cost⟩ := outset ab pa pj ja le dest
  intro B O
  have move : away a P j b b g := by unfold away erase track; grind
  exact s.holds (n:=n) (by omega) B (O.next move s.twin.open)

theorem exclude {u : Board} (s : Sent u a P j) (pa : ¬P a) (ja : j≠a) (pj : ¬P j)
    (le : size P≤2) (time : n+size P≤20)
    (ka : k≠a) (leg : (j,k) ∈ u.moves)
    (hx : Force (2*n+1) false (u.play true (j,k))) : False := by
  have safe := depart (n:=n) (Ne.symm ka) pa pj ja le time
  have cost (i : Sq) : 1 ≤ charge (u.play true (j,k)) i ∧
      (i≠a → 2 ≤ charge (u.play true (j,k)) i ∧
        ((¬P i ∧ i≠j) → 3 ≤ charge (u.play true (j,k)) i)) := by
    have low := cost_step leg true i
    simp at low
    by_cases same : i=j
    · subst i
      have := (s.gap j).2 ja pj
      simp at low
      grind
    obtain ⟨lo,extra⟩ := s.gap i
    simp [same] at low
    grind
  have O := no_force_first hx (no_x_win (fun i => (cost i).1))
  rw [next_active,grid_play leg,s.layout] at O
  obtain ⟨v,⟨l,hl,hit⟩,stop⟩ := safe _ O
  apply stop l hl
  intro i hi
  obtain ⟨lo,_⟩ := hit _ hi
  by_cases ia : i=a
  · exact .inl ia
  by_cases ik : i=k
  · exact .inr (.inl ik)
  obtain ⟨x,y⟩ := (cost i).2 ia
  exact .inr (.inr ⟨⟨ia,ik⟩,Nat.le_trans x lo,fun z => Nat.le_trans (y z) lo⟩)

open Prefix

/-- Includes all replies on ply 7, even after three exits that do not line up. -/
theorem response7 (path : List Sq) (nd : path.Nodup) (nc : 4∉path)
    (le : path.length ≤ 2) (j4 : j≠4) (fresh : j∉path) :
    ∀ k : Sq, ((j,k) ∈ (beforeX path j).moves ∧
      Force (40 - 2*path.length) false ((beforeX path j).play true (j,k))) ↔ k=4 := by
  obtain ⟨fr,num⟩ := path_standard nd nc
  have hp : ¬used path j := fresh
  obtain ⟨_,s,_,leg⟩ := playO fr j4 hp
  intro k
  have eq : 40-2*path.length = 2*(20-path.length) := by omega
  rw [eq]
  constructor
  · intro good
    apply Classical.byContradiction
    intro bad
    exact exclude s fr.launch.miss4 j4 hp (by omega) (by omega) bad (leg k) good.2.mono
  rintro rfl
  have high := upperMove (n:=20-path.length) fr j4 hp (by omega) (by omega)
  rw [ite_eq_right (show size (used path) ≠ 7 by omega)] at high
  exact ⟨leg 4,high⟩

#print axioms response7

end Rim
end
end UT3.Kernel
