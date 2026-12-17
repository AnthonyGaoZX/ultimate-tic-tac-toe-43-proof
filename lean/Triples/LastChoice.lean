import Triples.Opening

namespace Triples
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000

variable {Sq : Type} [Table Sq]
local notation "Sites" => SetV Sq
local notation "Profile" => ProfileV Sq
local notation "Grid" => GridV Sq
local notation "Goal" => GoalV Sq
local notation "Line" => Triple Sq
local notation "lines" => (Table.lines (V:=Sq))
local notation "Dim" => (Table.extra (V:=Sq) + 4)

local notation "Board" => Position Sq
variable {Z T : SetV Sq} {n h : Nat} {a b i j d : Sq} {u : Position Sq}

/- After an off-diagonal first move in the final clique, answer
with the target's loop. A failure to return can occur only once. -/
theorem two_sources (zi : Z i) (zj : Z j) (ij : i≠j) (time : n+1 < size Z) :
    Defend n (erase (clique Z) i j) (aim (erase (clique Z) i j) j)
      (Within (pair i j)) := by
  intro B play
  let e := erase (erase (clique Z) i j) j j
  have jj : erase (clique Z) i j j j := ⟨⟨zj,zj⟩,by grind⟩
  have back : e j i := ⟨⟨⟨zj,zi⟩,by grind⟩,by grind⟩
  have block : ¬e j j := by simp [e,erase]
  have rev (q : Sq) (ne : q≠i) (hq : e j q) : e q j := by
    unfold e erase clique at *
    grind
  rcases sweep block back rev (play.next jj ⟨i,back⟩) with
    ⟨v,hv,one⟩|⟨D,sub,spent,next⟩
  · exact ⟨v,hv,fun p hp => one _ (fun eq => hp (.inr eq))⟩
  let f := erase (clip e j D) j i
  have no : ¬D i := fun t => (sub _ t).1 rfl
  have ii : f i i := by
    simp [f,clip,e,erase,clique,zi,ij]
  let g := erase f i i
  have clear : ¬g i i := by simp [g,erase]
  have rev' (q : Sq) : g i q ↔ g q i := by
    unfold g f clip erase e erase clique
    grind
  have outside : size Z ≤ size (g i) + 2 := by
    have first := drop_le Z i
    have second := drop_le (fun x => Z x ∧ x≠i) j
    have room : size (fun x => (Z x ∧ x≠i) ∧ x≠j) ≤ size (g i) := by
      apply size_mono
      unfold g f clip erase e erase clique
      grind
    omega
  obtain ⟨v,hv,one⟩ := locked clear rev' (by omega : n-(size D+1) ≤ size (g i))
    _ (next.here ii)
  refine ⟨inc j (size D+1) v,hv,?_⟩
  intro p hp
  rw [inc_other (show p≠j from fun eq => hp (.inr eq))]
  exact one _ (fun eq => hp (.inl eq))

theorem remains (safe : 1 ≤ charge u i)
    (emptyLine : noLine ((u.play true (i,j)).mark true i)) :
    1 ≤ charge (u.play true (i,j)) i := by
  have no : ¬ u.owner true i := by intro h; simp [charge,h] at safe
  let v := u.play true (i,j)
  have free : ¬v.owner true i := by
    intro win
    obtain ⟨l,hl,all⟩ := (((owner_after _ _ _ _ _ _).mp win).resolve_left no).2.2.2
    exact emptyLine _ hl all
  change 1 ≤ charge v i
  rw [charge,ite_eq_right free]
  split
  · omega
  apply Nat.le_of_not_gt
  intro fee0
  obtain ⟨l,hl,h⟩ := fee_ready (S:=v.mark true i) (by omega)
  apply emptyLine l hl
  refine (touch_three l (P:=v.mark true i)).mpr ?_
  unfold missing bit at h
  split at h <;> split at h <;> split at h <;> grind

/- After a loop the next n visits can all be made in a chosen set,
even if the first move lay outside that set. -/
theorem after_loop (zi : Z i) (sub : ∀ p, T p → Z p)
    (time : n+1 < size Z) (room : n+1 ≤ size T) :
    Defend n (erase (clique Z) i i) (aim (erase (clique Z) i i) i) (Within T) := by
  intro B play
  by_cases done : n=0
  · exact ⟨nilV,play.1 done,fun _ _ => rfl⟩
  have : 0 < size (fun x => T x ∧ x≠i) := by have := drop_le T i; omega
  obtain ⟨k,tk,ki⟩ := pick this
  have zk := sub k tk
  have target : erase (clique Z) i i i k := ⟨⟨zi,zk⟩,by grind⟩
  let e := erase (erase (clique Z) i i) i k
  have stay : e k k := ⟨⟨⟨zk,zk⟩,by grind⟩,by grind⟩
  have closed : ∀ x y, e x y → Z y := fun _ _ q => q.1.1.2
  have cap (x : Sq) (zx : Z x) : n ≤ exitsTo e Z x := by
    have := enough (T:=Z) (q:=x) (clique Z) (fun _ h => ⟨zx,h⟩)
    have := fewer (clique Z) Z i i k x
    unfold e
    omega
  have access (x : Sq) (zx : Z x) : n ≤ exitsTo e T x + 1 := by
    have := enough (T:=T) (q:=x) (clique Z) (fun y h => ⟨zx,sub y h⟩)
    have := fewer (clique Z) T i i k x
    unfold e
    omega
  exact contain tk sub closed cap access _ (play.next target ⟨k,stay⟩)

/-- One independent set through the completion d suffices. -/
def Rooted (a b : Sq) (h : Nat) :=
  ∃ d : Sq, through a b d ∧ ∃ T : Sites, (∀ i, T i → others a b i) ∧
    T d ∧ h ≤ size T ∧ noLine T

theorem last_choice (root : Rooted a b h) (time : h < size (others a b))
    (layout : grid u = clique (others a b)) (safe : ∀ x, 1 ≤ charge u x) :
    ¬ Force (2*h) true u := by
  intro win
  obtain ⟨d,ln,T,sub,td,num,ok⟩ := root
  cases h with
  | zero => exact no_x_win safe win
  | succ n =>
    rw [Nat.mul_succ] at win
    obtain ⟨i,j,allow,hg,next⟩ := force_take win (no_x_win safe)
    have legal : u.moves (i,j) := ⟨allow,hg⟩
    rw [layout] at hg
    let w := u.play true (i,j)
    have positive (x : Sq) (ne : x≠i) : 1 ≤ charge w x := by
      have z := cost_step legal true x
      simp [ne] at z
      exact Nat.le_trans (safe x) z
    have no : ¬w.Won true := by
      rintro ⟨l,hl,won⟩
      apply noLine.pair i j l hl
      intro x hx
      by_cases xi : x=i
      · exact .inl xi
      have := positive x xi
      simp [charge,won _ hx] at this
    have after := no_force_first next no
    change Replies n (grid w) w.active (Budget w n) at after
    have reply : Replies n (erase (clique (others a b)) i j)
        (aim (erase (clique (others a b)) i j) j) (Budget w n) := by
      simpa only [w,next_active,grid_play',layout] using after
    by_cases ij : i=j
    · subst j
      obtain ⟨v,⟨l,hl,pay⟩,visits⟩ := after_loop hg.1 sub time num _ reply
      apply ok l hl
      intro x hx
      apply Classical.byContradiction
      intro out
      have zero := visits x out
      have charged := (pay x hx).1
      by_cases xi : x=i
      · subst x
        have neq : ¬through a b i := fun r =>
          out ((small_iff.mp (one_third a b) d i ln r) ▸ td)
        have vacant : noLine (w.mark true i) := by
          apply (noLine.three neq).sub
          intro p hit
          by_cases pa : p=a
          · exact .inl pa
          by_cases pb : p=b
          · exact .inr (.inl pb)
          have free : grid u i p := by rw [layout]; exact ⟨hg.1,pa,pb⟩
          exact .inr (.inr ((((mark_after _ _ _ _ _ _ _).mp hit).resolve_left free.1).2.2))
        have high : 1 ≤ charge w i := remains (safe i) vacant
        omega
      have := positive x xi
      omega
    obtain ⟨v,⟨l,hl,pay⟩,visits⟩ := two_sources hg.1 hg.2 ij time _ reply
    apply noLine.pair i j l hl
    intro x hx
    apply Classical.byContradiction
    intro out
    have := positive x (fun eq => out (.inl eq))
    have := visits x out
    have := (pay x hx).1
    omega

end
end Triples
