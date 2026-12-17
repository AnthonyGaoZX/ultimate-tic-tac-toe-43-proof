import UT3.Kernel.FourSet

/-! Two hubs, their remaining paired exits, and a clique of six exterior fields. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Guard

variable {a b c d f g h i j k p q r t x y z : Sq} {m n l : Nat} {Z U W S T R V L : Sites}
    {v : Profile} {e w : Grid} {B : Goal}

def fans (h b : Sq) (W U R : Sites) : Grid := fun i j =>
  (W i ∧ W j) ∨ (i=h ∧ R j) ∨ (j=h ∧ R i) ∨ (i=b ∧ U j) ∨ (j=b ∧ U i)

theorem Layout.web (g : Layout h b W S) (u : ∀ i, U i → W i) (r : ∀ i, R i → W i) :
    Web (fans h b W U R) h b W S := by
  have bh := g.bh
  have nb := g.nb
  have nh := g.nh
  refine ⟨g,?_,?_,?_,?_,fun _ hi => .inl ⟨hi,hi⟩⟩
  · unfold Sym fans;grind
  · unfold fans plus;grind
  · unfold fans;grind
  unfold fans;grind

theorem Layout.row (g : Layout h b W S) (u : ∀ i, U i → W i) (r : ∀ i, R i → W i) :
    fans h b W U R h = R := by
  have bh := g.bh
  have nb := g.nb
  have nh := g.nh
  have uh : ¬U h := fun t => nh (u _ t)
  funext j
  unfold fans
  grind

theorem Layout.zone (g : Layout h b W S) (u : ∀ i, U i → W i) (r : ∀ i, R i → W i)
    (larger : 4 < size R) :
    Zone (fans h b W U R) h b W S R := by
  refine ⟨g.web u r,r,?_,?_⟩
  · rw [g.row u r];exact fun _ h => h
  rw [g.row u r]
  exact choose_outside (by rw [g.four];exact larger)

theorem Layout.rich (g : Layout h b W S) (u : ∀ i, U i → W i)
    (_r : ∀ i, R i → W i) (many : m+2 ≤ size U) :
    Wide (fans h b W U R) b W S m := by
  have small : m+2 ≤ size W := Nat.le_trans many (size_mono u)
  constructor
  · intro i vi
    apply Nat.le_trans many
    apply size_mono
    intro j uj
    have wj := u j uj
    refine ⟨?_,.inl wj⟩
    unfold plus at vi
    unfold fans
    grind
  obtain ⟨p,w⟩ := pick (S:=rest2 W S) (by rw [g.two];decide)
  exact ⟨p,w,Nat.le_trans small (size_mono fun i hi => ⟨.inl ⟨w.1,hi⟩,hi⟩)⟩

theorem Layout.pay (g : Layout h b W S) (u : ∀ i, U i → W i)
    (r : ∀ i, R i → W i) (larger : 4 < size R) (many : m+2 ≤ size U) :
    Budget (fans h b W U R) b W S R m := by
  have common : m+1 ≤ size (fun i => U i ∧ R i) := by
    have eq : size (fun i => W i ∧ R i) = size R := size_eq (by grind)
    have part1 := partition W R
    have part2 := partition U R
    have le : size (fun i => U i ∧ ¬R i) ≤ size (fun i => W i ∧ ¬R i) :=
      size_mono fun i hi => ⟨u i hi.1,hi.2⟩
    rw [eq,g.six] at part1
    omega
  refine ⟨g.rich u r many,?_⟩
  intro i vi
  apply Nat.le_trans common
  apply size_mono
  rintro j ⟨uj,rj⟩
  have wj := r j rj
  refine ⟨?_,rj⟩
  unfold plus at vi
  unfold fans
  grind

theorem Layout.standard (g : Layout h b W S) (u : ∀ i, U i → W i)
    (r : ∀ i, R i → W i) (larger : 4 < size R)
    (many : 2 ≤ size U) (time : n+2 ≤ size U + size R) :
    Defend n (fans h b W U R) (aim (fans h b W U R) h) (Cap h b S R) := by
  apply (g.zone u r larger).guard (g.pay (m:=size U-2) u r larger (by omega))
  rw [g.row u r];omega

theorem Layout.forced (g : Layout h b W S) (u : ∀ i, U i → W i)
    (r : ∀ i, R i → W i) (larger : 4 < size R)
    (many : 2 ≤ size U) (time : n+2 ≤ size U + size R) (rk : R k) (sk : S k) :
    Secure n (erase (fans h b W U R) h k) (some k) (Cap h b S R) := by
  apply (g.zone u r larger).hold _ (by rw [g.row u r];exact rk) sk
  intro le
  rw [g.row u r]
  exact g.pay u r larger (by omega)

theorem Layout.close (g : Layout h b W S) (vi : plus W b i) :
    6 ≤ supply (fans h b W W W) W i := by
  rw [← g.six]
  apply size_mono
  intro j wj
  unfold plus at vi
  unfold fans;grind

theorem Layout.patch (g : Layout h b W S) (sk : S k) (wj : W j) (kj : k≠j) :
    Budget (both (fans h b W W W) k j) b W S W 4 := by
  let F := fans h b W W W
  let e := both F k j
  have nb := g.nb
  have wk := g.sub _ sk
  have untouched (i : Sq) (ik : i≠k) (ij : i≠j) (vi : plus W b i) :
      6 ≤ supply e W i := by
    apply Nat.le_trans (g.close vi)
    apply size_mono
    unfold e both erase
    grind
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i hi
    rcases hi with wi|eq
    · have v : size (plus W b) = 7 := (insert_eq g.nb).trans (by rw [g.six])
      have prior : size (plus W b) ≤ supply F (plus W b) i := by
        apply size_mono
        unfold F fans plus;grind
      have := oneLost F (plus W b) i kj
      change 6 ≤ supply e (plus W b) i
      unfold e;omega
    subst i
    have kb : b≠k := by grind
    have jb : b≠j := by grind
    exact Nat.le_trans (untouched b kb jb (.inr rfl))
      (size_mono (fun _ h => ⟨h.1,.inl h.2⟩))
  · have d := drop_le (rest2 W S) j
    rw [g.two] at d
    obtain ⟨p,hp,pj⟩ := pick (S:=without (rest2 W S) j) (by unfold without;omega)
    have pk : p≠k := fun eq => hp.2 (eq.symm ▸ sk)
    exact ⟨p,hp,untouched p pk pj (.inl hp.1)⟩
  intro i vi
  have t : 6 ≤ supply F W i := g.close vi
  have := oneLost F W i kj
  change 5 ≤ supply (both F k j) W i
  omega

theorem Layout.deflect (g : Layout h b W S) (sk : S k) (wj : W j) :
    let F := erase (erase (fans h b W W W) h k) k j
    Defend 10 F (aim F j) (Cap h b S W) := by
  have z := g.zone (U:=W) (R:=W) (fun _ x => x) (fun _ x => x) (by rw [g.six];decide)
  have wk := g.sub _ sk
  have kh := g.away (i:=k) (.inl wk)
  have y : fans h b W W W h k := by rw [g.row (U:=W) (R:=W) (fun _ x => x) (fun _ x => x)];exact wk
  have deg : size (fans h b W W W h) = 6 := by
    rw [g.row (U:=W) (R:=W) (fun _ x => x) (fun _ x => x),g.six]
  by_cases kj : k=j
  · subst j
    apply z.doubled (m:=5) _ (fun i hi => g.close hi) sk y (by omega)
    intro i hi
    apply Nat.le_trans (show 2 ≤ 6 by decide)
    exact Nat.le_trans (g.close (.inl hi)) (size_mono fun _ z => ⟨z.1,.inl z.2⟩)
  let F := fans h b W W W
  let e := both F k j
  have jh := g.away (i:=j) (.inl wj)
  have new := z.move sk _ (Ne.symm kj)
  have same : e h = F h := by funext i; unfold e both erase;grind
  have eq : erase (erase (erase F h k) k j) j k = erase e h k := by
    apply grid_eq
    unfold e both erase
    grind
  have limit : Limit e h b W S W 10 := by
    intro _
    rw [same,show size (F h) = 6 from deg]
    exact g.patch sk wj kj
  have keep : e h k := by rw [same];exact y
  have back : erase (erase F h k) k j j k := ⟨⟨.inl ⟨wj,wk⟩,by grind⟩,by grind⟩
  dsimp only
  intro B reply
  change Replies 10 (erase (erase F h k) k j) _ B at reply
  have play := reply.here back
  have openK : erase e h k k k := ⟨new.loops _ wk,by grind⟩
  rw [eq,aim_open openK] at play
  exact new.hold limit keep sk B play

#print axioms Layout.deflect

end Guard
end
end UT3.Kernel
