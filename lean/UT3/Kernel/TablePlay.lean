import UT3.Kernel.TwentyFour

/-! When can two globally optimal strategies produce a prescribed finite line? Histories in the policy are newest first. Plans and observed moves are chronological. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Optimal
open Prefix

variable {n t : Nat} {x : Bool} {z : Plain} {u : Board} {past rest plan : List Move}
    {A B D : Player} {m : Move}


def Track (A B : Player) : List Move → Bool → Plain → List Move → Prop
  | [], _, _, _ => True
  | m::ms, x, z, past =>
    z.won true=false ∧ z.won false=false ∧ ∃ h : z.moves ≠ [],
      ((if x then A else B) past z h).val=m ∧
      Track A B ms (!x) (z.play x m) (m::past)

def Achievable (ms : List Move) : Prop :=
  ∃ A B : Player,
    (∀ D, WonBy A D 43 true start []) ∧
    (∀ C, ∀ n<43, ¬WonBy C B n true start []) ∧
    Track A B ms true start []

def Stays : List Move → Nat → Bool → Board → Prop
  | [], n, x, u => ExactLeft n x u
  | m::ms, n, x, u =>
    ExactLeft n x u ∧ m∈u.moves ∧ Stays ms (n-1) (!x) (u.play x m)

def changeAt (k : Nat) (A B : Player) : Player :=
  fun past z h => if past.length < k then A past z h else B past z h

theorem same {A' B' : Player}
    (ha : ∀ p : List Move, past.length≤p.length → A p=A' p)
    (hb : ∀ p : List Move, past.length≤p.length → B p=B' p) :
    WonBy A B n x z past ↔ WonBy A' B' n x z past := by
  induction n generalizing x z past with
  | zero => rfl
  | succ n ih =>
    rw [WonBy,WonBy]
    apply or_congr_right
    apply and_congr_right
    intro _
    apply exists_congr
    intro h
    have e : (if x then A else B) past = (if x then A' else B') past := by
      cases x
      · exact hb past (Nat.le_refl _)
      exact ha past (Nat.le_refl _)
    rw [e]
    apply ih
    · exact fun p hp => ha p (by simp only [List.length_cons] at hp;omega)
    exact fun p hp => hb p (by simp only [List.length_cons] at hp;omega)

theorem after (D E : Player) (p : List Move) (hp : (m::past).length ≤ p.length) :
    changeAt (past.length+1) D E p = E p := by
  funext z h
  exact ite_eq_right (Nat.not_lt.mpr hp)

theorem step_iff (hx : z.won true=false) (ho : z.won false=false) (h : z.moves≠[])
    (hit : ((if x then A else B) past z h).val=m) :
    WonBy A B (n+1) x z past ↔ WonBy A B n (!x) (z.play x m) (m::past) := by
  rw [WonBy]
  constructor
  · rintro (won|⟨_,q,cont⟩)
    · exact (by simp [hx] at won)
    simp only [show ((if x then A else B) past z q).val=m from hit] at cont
    exact cont
  intro cont
  refine .inr ⟨ho,h,?_⟩
  simp only [hit];exact cont

theorem residual (hx : z.won true=false) (ho : z.won false=false) (h : z.moves≠[])
    (hit : ((if x then A else B) past z h).val=m)
    (hi : ∀ D, WonBy A D (n+1) x z past) (lo : ∀ C, ¬WonBy C B (t+1) x z past) :
    (∀ D, WonBy A D n (!x) (z.play x m) (m::past)) ∧
    (∀ C, ¬WonBy C B t (!x) (z.play x m) (m::past)) := by
  constructor
  · intro D
    let E := changeAt (past.length+1) B D
    have eq : ((if x then A else E) past z h).val=m := by
      cases x <;> simpa [E,changeAt] using hit
    exact (same (fun _ _ => rfl) (after B D)).mp ((step_iff hx ho h eq).mp (hi E))
  intro C cont
  let E := changeAt (past.length+1) A C
  have eq : ((if x then E else B) past z h).val=m := by
    cases x <;> simpa [E,changeAt] using hit
  exact lo E ((step_iff hx ho h eq).mpr ((same (after A C) (fun _ _ => rfl)).mpr cont))


theorem timed (hn : 0<n)
    (hi : ∀ D, WonBy A D n x (view u) past)
    (lo : ∀ C, ¬WonBy C B (n-1) x (view u) past) : ExactLeft n x u := by
  refine ⟨?_,?_⟩
  · rw [plain_equiv]
    apply Classical.byContradiction
    intro no
    exact o_history (past:=past) rfl no A (hi _)
  intro t lt early
  have can := (plain_equiv _ _ _).mp (early.weaken (show t≤n-1 by omega))
  exact lo _ (x_history rfl can B)

theorem stays (ht : rest.length<n)
    (hi : ∀ D, WonBy A D n x (view u) past)
    (lo : ∀ C, ¬WonBy C B (n-1) x (view u) past)
    (track : Track A B rest x (view u) past) : Stays rest n x u := by
  induction rest generalizing n x u past with
  | nil => exact timed (by omega) hi lo
  | cons m ms ih =>
    simp only [List.length_cons] at ht
    obtain ⟨hx,ho,h,hit,more⟩ := (Track.eq_2 ..).mp track
    have done := timed (by omega) hi lo
    have legal : m∈u.moves := by
      rw [← view_moves,← hit]
      exact Subtype.property _
    refine ⟨done,legal,?_⟩
    cases n with
    | zero => omega
    | succ n =>
      have ht' : ms.length<n := by omega
      have hw : ∀ C, ¬WonBy C B (n-1+1) x (view u) past := by
        rw [Nat.sub_add_cancel (by omega : 1≤n)]
        exact lo
      obtain ⟨a,b⟩ := residual hx ho h hit hi hw
      rw [← view_play legal] at a b more
      exact ih ht' a b more

theorem achievable_stays (ht : rest.length<43) (t : Achievable rest) :
    Stays rest 43 true empty := by
  obtain ⟨A,B,hi,lo,track⟩ := t
  rw [← view_start] at hi lo track
  exact stays ht hi (fun C => lo C 42 (by decide)) track

#print axioms achievable_stays


end Optimal
end
end UT3.Kernel
