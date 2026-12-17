import UT3.Kernel.Pairs

/-! When at most three exterior returns are left, use the matching bound on the last critical return. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Ring
open Rim

variable {a b c f g h i j k p q r t x y z : Sq} {m n : Nat} {Z U W S T R : Sites} {v d : Profile}
    {e w F : Grid} {P : Goal}

theorem wheelAt (ab : a≠b) (sub : ∀ i, U i → outer a b c i)
    (cap : size U ≤ 3) (cold : T c) (line : through a b c) (time : n ≤ 6 + size U)
    (small : size (hot a b T) ≤ 4)
    (degree : 3 ≤ size U → ∀ i, size (danger a b c T i) ≤ 1) :
    Secure n (wheel a b U) none (Delay a b T) := by
  by_cases few : size U≤2
  · exact wheel8 ab (fun i u => (sub _ u).1) cold line (by omega) time
  have rel := make line sub (by omega) small (degree (by omega))
  exact (rel.wheel9 ab (n:=n) (by omega)).mono fun _ cap => cap.delay line cold

variable {I : Prop}

def Continuation (a b k : Sq) (T V : Sites) : Prop :=
  ∀ U, (∀ p, U p → V p) → (∀ p, U p → outer a b k p) →
    ∀ m, m ≤ 6 + size U → Secure m (wheel a b U) none (Delay a b T)

theorem wait9 (diff : different a b c) (sub : ∀ i, U i → outer a b c i)
    (time : n ≤ 6 + size U + bit I)
    (finish : ∀ m, m ≤ 6 + size U → Secure m (wheel a b U) none (Delay a b T)) :
    Secure n (links (wheel a b U) a b I) (aim (links (wheel a b U) a b I) a)
      (Delay a b T) := by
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
      obtain ⟨v,hv,ok⟩ := finish n (by omega) _ jump
      exact ⟨add a v,hv,ok.add (.inl rfl)⟩
  · have eq : links (wheel a b U) a b I = wheel a b U := by
      apply grid_eq
      simp [links,h]
    rw [bit_false h] at time
    rw [eq,aim_empty dead]
    exact finish n (by omega)


theorem lastKey (s : Twin e a b f False) (z : others a b k)
    (used : e f k) (kb : ¬e k b) (one : size (fromZ e a b a) ≤ 1)
    (next : Continuation a b k T (extra e a b))
    (time : n+1 ≤ credit e a b) :
    Defend n (erase e f k) (aim (erase e f k) k) (Delay a b T) := by
  have ka := (s.returnable z used).resolve_left kb
  have diff : different a b k := ⟨s.ne,Ne.symm z.1,Ne.symm z.2⟩
  let U := fromZ e a b b
  have sub : ∀ i, U i → outer a b k i := fun i h => ⟨h.1,fun eq => kb (eq ▸ h.2)⟩
  have main : ∀ i, U i → extra e a b i := by
    intro i hi
    exact ⟨hi,fun h => (sub _ hi).2 (small_iff.mp one i k ⟨hi.1,h⟩ ⟨z,ka⟩)⟩
  rw [Center.last_form s z used ka one]
  intro B O
  have no : ¬links (wheel a b U) a b (e a b) k a := by
    have ab := s.ne
    have ac := z.1
    have bc := z.2
    have na : ¬U a := fun t => (sub _ t).1.1 rfl
    unfold links wheel others
    grind
  have X := O.here (r:=a) (.inr ⟨rfl,rfl⟩)
  rw [remove_edge no] at X
  have bound : n ≤ 6 + size U + bit (e a b) := by
    unfold U
    unfold credit at time
    omega
  exact wait9 diff sub bound (next U main sub) B X

theorem reduceHub (s : Twin e a b f False) (col : through a b k)
    (next : Continuation a b k T (extra e a b)) (time : n ≤ credit e a b) :
    Secure n e (some f) (Delay a b T) := by
  induction n generalizing e f with
  | zero => exact fun _ play => ⟨nilV,play,Delay.stop a b T⟩
  | succ n ih =>
    intro P play
    rcases play.at with stop|⟨z,hz,O⟩
    · exact ⟨nilV,stop,Delay.stop _ _ _⟩
    have atF := s.atF
    have ne := s.ne
    have claim (w : Grid) (g : Sq) (inv : Twin w a b g False)
        (down : ∀ q, extra w a b q → extra e a b q)
        (cost : credit w a b + 1 = credit e a b)
        (again : Race n w (aim w g) (shift P f)) :
        ∃ v, P v ∧ Delay a b T v := by
      obtain ⟨x,hx⟩ := inv.open
      rw [aim_open hx] at again
      obtain ⟨v,hv,ok⟩ := ih inv (fun U take => next U (fun q t => down q (take q t))) (by omega) _ again
      exact ⟨add f v,hv,ok.add atF⟩
    by_cases outer : others a b z
    · have proceed (g : Sq) (hg : e z g) (gB : g=a ∨ g=b)
          (pr : e z b → g=b) (remain : g=a → 1 < size (fromZ e a b a)) :
          ∃ v, P v ∧ Delay a b T v := by
        obtain ⟨inv,cost⟩ := s.outer_step outer hz hg gB pr remain
        apply claim _ _ inv _ cost (O.here ⟨hg,by unfold others at outer; grind⟩)
        unfold extra fromZ turn erase others
        grind
      by_cases back : e z b
      · exact proceed b back (.inr rfl) (by simp) (by grind)
      by_cases last : size (fromZ e a b a) ≤ 1
      · by_cases key : through a b z
        · have eq := small_iff.mp (one_third a b) _ _ key col
          subst z
          obtain ⟨v,hv,ok⟩ := lastKey s outer hz back last next time _ O
          exact ⟨add f v,hv,ok.add atF⟩
        obtain ⟨v,hv,ok⟩ := Center.nonkey s outer hz back last key time _ O
        exact ⟨add f v,hv,(Delay.weak ok).add atF⟩
      exact proceed a ((s.returnable outer hz).resolve_left back) (.inl rfl)
        (by grind) (by omega)
    have aa := s.aa
    have bb := s.bb
    have link := s.internal
    unfold others at outer
    have eab : e a b := by grind
    have eba : e b a := link.mp eab
    obtain ⟨inv,cost⟩ := s.inside eab
    have down : ∀ q, extra (both e a b) a b q → extra e a b q := by
      unfold extra fromZ both erase others
      grind
    rcases atF with u|u
    · subst f
      have : z=b := by grind
      subst z
      exact claim _ _ inv down cost (O.here ⟨eba,by grind⟩)
    · subst f
      have : z=a := by grind
      subst z
      have flip : both e a b = both e b a := by
        apply grid_eq
        unfold both erase
        grind
      rw [flip] at inv cost down
      exact claim _ _ inv down cost (O.here ⟨eab,by grind⟩)


theorem repeatHub (s : Twin e a b f False) (col : through a b k) (cold : T k)
    (small : size (hot a b T)≤4)
    (cap : size (extra e a b) ≤ 3)
    (degree : 3 ≤ size (extra e a b) → ∀ i, size (danger a b k T i) ≤ 1)
    (time : n ≤ credit e a b) :
    Secure n e (some f) (Delay a b T) := by
  apply reduceHub s col _ time
  intro U take sub m limit
  have le := size_mono take
  exact wheelAt col.1 sub (by omega) cold col limit small (fun many => degree (by omega))

end Ring
end
end UT3.Kernel
