import UT3.Kernel.Core

/-! The last free move for O in the second stage. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical


def Last (W M : Sites) (b c : Sq) (B C : Prop) (v : Profile) : Prop :=
  noLine (fun i =>
    (i=b ∧ (B ∨ 0 < v i)) ∨ (i=c ∧ (C ∨ 0 < v i)) ∨
    (W i ∧ (2 ≤ v i ∨ (M i ∧ 0 < v i))))

structure Ready (W M : Sites) (B C : Prop) (L : Nat) : Prop where
  hot : ∀ i, M i → W i
  bound : size M ≤ L
  separate : L ≤ 2 → ¬ (B ∧ C)
  few : L ≤ 2 → B ∨ C → size M ≤ 1

def additional (M : Sites) (b c : Sq) (B C : Prop) (p : Sq) : Prop :=
  ∃ j, M j ∧ ((B ∧ through b j p) ∨ (C ∧ through c j p))

variable {e : Grid} {W M : Sites} {b c p : Sq} {L n : Nat} {B C : Prop}

theorem Ready.exclude (h : Ready W M B C L) (small : L ≤ 2) (b c : Sq) :
    size (fun p => through b c p ∨ additional M b c B C p) ≤ 2 := by
  have extra : size (additional M b c B C) ≤ 1 := by
    rw [small_iff]
    rintro i j ⟨r,mr,ri⟩ ⟨s,ms,sj⟩
    have diff := h.separate small
    have u := small_iff.mp (h.few small (by grind)) r s mr ms
    subst s
    rcases ri with ⟨B',ri⟩|⟨C',ri⟩
    · exact small_iff.mp (one_third b r) _ _ ri (by grind)
    · exact small_iff.mp (one_third c r) _ _ ri (by grind)
  have := one_third b c
  have := union_bound (through b c) (additional M b c B C)
  omega

theorem Ready.safe {v : Profile} (h : Ready W M B C L) (small : L ≤ 2)
    (nb : ¬W b) (nc : ¬W c)
    (safe : ¬ (through b c p ∨ additional M b c B C p))
    (cap : Trim W M p v) : Last W M b c B C v := by
  obtain ⟨x,hx⟩ := cap
  have bound (j : Sq) (ne : j≠p) := hx j ne
  have sc : ¬ through b c p := fun z => safe (.inl z)
  have sep := h.separate small
  by_cases mx : M x
  · have wx := h.hot x mx
    have xb : x≠b := by grind
    have xc : x≠c := by grind
    have add : ¬ ((B ∧ through b x p) ∨ (C ∧ through c x p)) :=
      fun he => safe (.inr ⟨x,mx,he⟩)
    have vb : 0 < v b → b=p := by
      intro gt
      apply Classical.byContradiction
      intro ne
      have z := (bound b ne).2 (Ne.symm xb) (fun h => nb h.1.1)
      omega
    have vc : 0 < v c → c=p := by
      intro gt
      apply Classical.byContradiction
      intro ne
      have z := (bound c ne).2 (Ne.symm xc) (fun h => nc h.1.1)
      omega
    have outer (j : Sq) (_m : W j) (d : 2 ≤ v j ∨ M j ∧ 0 < v j) : j=p ∨ j=x := by
      by_cases jp : j=p
      · exact .inl jp
      obtain ⟨lim,unused⟩ := bound j jp
      have high := d.resolve_left (by omega)
      exact Or.inr (Classical.byContradiction fun ne => by
        have z := unused ne (fun q => q.2 high.1)
        omega)
    by_cases yes : B
    · apply (noLine.three (a:=b) (b:=x) (c:=p) (by grind)).sub
      unfold trio
      grind
    · by_cases oc : C
      · apply (noLine.three (a:=c) (b:=x) (c:=p) (by grind)).sub
        unfold trio
        grind
      · apply (noLine.pair x p).sub
        unfold pair
        grind
  · apply (noLine.three sc).sub
    intro i hi
    unfold trio
    rcases hi with h|h|h
    · exact .inl h.1
    · exact .inr (.inl h.1)
    · right; right
      apply Classical.byContradiction
      intro ne
      obtain ⟨lim,unused⟩ := bound i ne
      have hot := h.2.resolve_left (by omega)
      have ix : i≠x := by grind
      have z := unused ix (fun hz => hz.2 hot.1)
      omega

theorem Core.heavy (h : Core e W b c)
    (time : n ≤ 7)
    (linked2 : n = 7 → 2 ≤ size (linked e W b c))
    (attached2 : n = 6 → 2 ≤ size (attached e W b c)) :
    Defend n e none (Last W M b c B C) := by
  have goal (p : Sq) (hp : W p) (safe : ¬ through b c p)
      (time : n ≤ degree e b c p) : Defend n e none (Last W M b c B C) := by
    intro P play
    obtain ⟨v,hv,alone⟩ := h.freeze hp time _ play
    refine ⟨v,hv,(noLine.three safe).sub ?_⟩
    intro i hi
    unfold trio
    by_cases other : i=p
    · exact Or.inr (.inr other)
    have z := alone i other
    grind
  have ban := one_third b c
  by_cases three : n=7
  · have := linked2 three
    have lt : size (through b c) < size (linked e W b c) := by omega
    obtain ⟨p,⟨hp,pb,pc⟩,safe⟩ := choose_outside lt
    exact goal _ hp safe (by unfold degree; rw [bit_true pb,bit_true pc]; omega)
  by_cases four : n=6
  · have := attached2 four
    have lt : size (through b c) < size (attached e W b c) := by omega
    obtain ⟨p,⟨hp,attached'⟩,safe⟩ := choose_outside lt
    apply goal p hp safe
    unfold degree
    rcases attached' with pb|pc
    · rw [bit_true pb]; omega
    · rw [bit_true pc]; omega
  obtain ⟨p,hp,safe⟩ := choose_outside (S:=W) (T:=through b c) (by rw [h.six]; omega)
  exact goal _ hp safe (by unfold degree; omega)


theorem Core.last (h : Core e W b c)
    (exactSize : costed e W b c + L = 12)
    (remain : n + L ≤ 10)
    (pre : Ready W M B C L) :
    Defend n e none (Last W M b c B C) := by
  have sc := h.count
  obtain ⟨sub,lim⟩ := h.at_most
  have bc := bit_le (e b c)
  have left := h.limit b
  have right := h.limit c
  unfold costed at exactSize
  by_cases small : L ≤ 2
  · have num : 3 ≤ size (linked e W b c) := by omega
    have lt := Nat.lt_of_le_of_lt (pre.exclude small b c) (Nat.lt_of_lt_of_le (by decide : 2 < 3) num)
    obtain ⟨p,⟨hp,pb,pc⟩,safe⟩ := choose_outside lt
    have eq : degree e b c p = 7 := by simp [degree,pb,pc]
    have m := pre.bound
    have := supply_le e M b
    have := supply_le e M c
    have := bit_le (e b p)
    have := bit_le (e c p)
    intro P play
    obtain ⟨v,hv,cap⟩ := h.trim (M:=M) (n:=n) hp (by rw [eq]; omega) _ play
    exact ⟨v,hv,pre.safe small h.nb h.nc safe cap⟩
  exact h.heavy (by omega) (by intro; omega) (by intro; omega)

end
end UT3.Kernel
