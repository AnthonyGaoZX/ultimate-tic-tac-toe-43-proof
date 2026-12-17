import UT3.Kernel.Quiet

/-! The final outside edge can also be examined while its other return is still available. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Center
open Prefix

variable {a b c d f i j k p q r : Sq} {m n : Nat} {T I W P M U S D : Sites} {v : Profile}
    {e w : Grid} {g : Option Sq} {B : Goal} {u : Board} {path : List Sq}


theorem last_form (s : Twin e a b f False) (z : others a b c)
    (used : e f c) (ca : e c a) (one : size (fromZ e a b a) ≤ 1) :
    erase e f c = edge (links (wheel a b (fromZ e a b b)) a b (e a b)) c a := by
  have atF := s.atF
  have ab := s.ne
  have ac := z.1
  have bc := z.2
  let U := fromZ e a b b
  have single (i : Sq) (hi : others a b i) : e i a ↔ i=c := by
    exact ⟨fun h => small_iff.mp one i c ⟨hi,h⟩ ⟨z,ca⟩, fun eq => eq.symm ▸ ca⟩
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
        simp [used,ca] at bal
        by_cases x : e b c <;> by_cases y : e c b <;> simp [x,y] at bal <;> grind
      · have na : ¬e a c := by grind
        rw [bf] at used
        simp [used,ca,na] at bal
        by_cases y : e c b <;> simp [y] at bal <;> grind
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

  exact eq

theorem turn_aside {J : Prop} (diff : different a b c) (sub : ∀ i, U i → outer a b c i)
    (safe : ¬through a b c) (time : n ≤ 6+size U+bit J) :
    Defend n (edge (links (wheel a b U) a b J) c a)
      (aim (edge (links (wheel a b U) a b J) c a) c) (safePair a b True) := by
  have ab := diff.1
  have ac := diff.2.1
  have bc := diff.2.2
  have na : ¬U a := fun z => (sub _ z).1.1 rfl
  have nb : ¬U b := fun z => (sub _ z).1.2 rfl
  have nc : ¬U c := fun z => (sub _ z).2 rfl
  have ok : noLine (allowed a b c True) := (noLine.three safe).sub
    (by unfold allowed trio; grind)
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
  have eq : edge (links (wheel a b U) a b J) c a =
      edge (edge (links e a b J) c a) c c := by
    apply grid_eq
    unfold edge links e erase wheel others
    grind
  rw [eq]
  exact diversion core missing (by omega) ok

theorem nonkey (s : Twin e a b f False) (z : others a b c)
    (used : e f c) (cb : ¬e c b) (one : size (fromZ e a b a) ≤ 1)
    (safe : ¬through a b c) (time : n+1 ≤ credit e a b) :
    Defend n (erase e f c) (aim (erase e f c) c) (safePair a b True) := by
  have ca := (s.returnable z used).resolve_left cb
  have diff : different a b c := ⟨s.ne,Ne.symm z.1,Ne.symm z.2⟩
  rw [last_form s z used ca one]
  apply turn_aside diff _ safe
  · unfold credit at time
    omega
  intro i hi
  exact ⟨hi.1,fun eq => cb (eq ▸ hi.2)⟩

theorem key (s : Twin e a b f False) (z : others a b k)
    (used : e f k) (ca : e k a) (cb : e k b) (gone : ¬e a b)
    (one : size (fromZ e a b a) ≤ 1) (time : n+1 ≤ credit e a b) :
    Defend n (erase e f k) (aim (erase e f k) k) (Quiet a b) := by
  have diff : different a b k := ⟨s.ne,Ne.symm z.1,Ne.symm z.2⟩
  have ab := s.ne
  have ka := z.1
  have kb := z.2
  let U := fromZ e a b b
  have ku : U k := ⟨z,cb⟩
  have na : ¬ U a := fun h => h.1.1 rfl
  have nb : ¬ U b := fun h => h.1.2 rfl
  let w := erase (wheel a b U) k k
  have dead : emptyRow w a := by unfold emptyRow w erase wheel others; grind
  have core : Core w (outer a b k) b k := by
    refine ⟨Ne.symm kb,by simp [outer,others],by simp [outer],num_outer diff,?_,?_,?_⟩
    · unfold Sym w erase wheel others; grind
    · unfold w erase wheel outer others; grind
    unfold w erase wheel outer others; grind
  have up : supply w (outer a b k) b + 1 = size U := by
    have eq : supply w (outer a b k) b = size (fun i => U i ∧ i≠k) := by
      apply size_eq
      unfold w erase wheel outer others
      grind
    rw [eq,drop_eq ku]
  have down : supply w (outer a b k) k = 6 := by
    rw [←core.six]
    apply size_eq
    unfold w erase wheel outer others
    grind
  have cnt : n ≤ supply w (outer a b k) b + supply w (outer a b k) k + 1 := by
    unfold credit at time
    rw [bit_false gone] at time
    unfold U at up
    omega
  have eq : edge (links (wheel a b (fromZ e a b b)) a b (e a b)) k a =
      edge (edge w k a) k k := by
    change edge (links (wheel a b U) a b (e a b)) k a = _
    apply grid_eq
    unfold w erase wheel edge links others
    grind
  rw [last_form s z used ca one,eq]
  exact protect core diff dead (by simp [w,erase]) cnt

#print axioms nonkey
#print axioms key

end Center
end
end UT3.Kernel
