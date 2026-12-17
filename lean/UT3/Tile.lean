import UT3.Game
/-! Arithmetic of the ten ternary digits. The only finite split is
on the nine possible weights. No native computation is needed. -/
namespace UT3

def Power (a : Nat) := a=1 ∨ a=3 ∨ a=9 ∨ a=27 ∨ a=81 ∨ a=243 ∨ a=729 ∨ a=2187 ∨ a=6561
theorem powers : ∀ i : Sq, Power (3^i.val) := by unfold Power; decide
theorem fill_value (n c : Nat) (j : Sq) (hn : n < 59049) (hc : c < 3)
    (h : n / (3^j.val) % 3 = 0) :
    n+c*3^j.val < 59049 ∧ (n+c*3^j.val)/19683 = n/19683 := by
  rcases powers j with h' | h' | h' | h' | h' | h' | h' | h' | h' <;>
    rw [h'] at h ⊢ <;> omega

set_option maxHeartbeats 2000000 in
theorem fill_trit (n c : Nat) (i j : Sq) (hc : c < 3)
    (h : n / (3^j.val) % 3 = 0) :
    (n+c*3^j.val) / 3^i.val % 3 = if i=j then c else n/3^i.val%3 := by
  have he : ∀ i j : Sq, i = j ↔ 3^i.val = 3^j.val := by decide
  simp only [he i j]
  rcases powers j with hj | hj | hj | hj | hj | hj | hj | hj | hj <;>
    rcases powers i with hi | hi | hi | hi | hi | hi | hi | hi | hi <;>
    rw [hj] at h ⊢ <;> rw [hi] <;> split <;> omega

theorem seal_field (n c : Nat) (hn : n / 19683 = 0) (hc : c < 3) :
    n+c*19683 < 59049 ∧ (n+c*19683)/19683 = c ∧
    ∀ i : Sq, (n+c*19683)/3^i.val%3 = n/3^i.val%3 := by
  refine ⟨by omega,by omega,?_⟩
  intro i
  rcases powers i with h | h | h | h | h | h | h | h | h <;>
    rw [h] <;> omega

theorem free_digit {z : Tile} {j : Sq} (hj : j ∈ vacant z) : digit z j = 0 := by
  rw [vacant_eq] at hj
  exact of_decide_eq_true (List.mem_filter.mp hj).2

def updateDigit (z : Tile) (x : Bool) (j i : Sq) : Nat :=
  if i = j then color x else digit z i

def updatedOwner (z : Tile) (x : Bool) (j : Sq) : Nat :=
  if owner z != 0 then owner z
  else if aligns (fun i => updateDigit z x j i == color x) then color x else 0

theorem put_spec (z : Tile) (x : Bool) (j : Sq) (hj : j ∈ vacant z) :
    (∀ i : Sq, digit (put z x j) i = updateDigit z x j i) ∧
    owner (put z x j) = updatedOwner z x j := by
  rw [put_eq]
  have hc : color x < 3 := by cases x <;> decide
  have hz := free_digit hj
  let v : Tile := Fin.ofNat 59049 (z.val + color x * 3^j.val)
  have h := fill_value z.val (color x) j z.isLt hc hz
  have hv : v.val = z.val + color x * 3^j.val := by
    unfold v
    rw [Fin.val_ofNat, Nat.mod_eq_of_lt h.1]
  have ho : owner v = owner z := by unfold owner; rw [hv]; exact h.2
  have hd : ∀ i, digit v i = updateDigit z x j i := by
    intro i
    unfold digit
    rw [hv]
    exact fill_trit z.val (color x) i j hc hz
  unfold mark
  dsimp only
  change (∀ i, digit (if owner z == 0 && aligns (fun i => digit v i == color x)
    then Fin.ofNat 59049 (v.val + color x * 19683) else v) i = _) ∧
    owner (if owner z == 0 && aligns (fun i => digit v i == color x)
        then Fin.ofNat 59049 (v.val + color x * 19683) else v) = _
  simp only [hd]
  by_cases old : owner z = 0
  · by_cases win : aligns (fun i => updateDigit z x j i == color x) = true
    · have hs := seal_field v.val (color x) (ho.trans old) hc
      simp only [old, beq_self_eq_true, win, Bool.and_self, ↓reduceIte,
        updatedOwner, bne_self_eq_false, Bool.false_eq_true]
      constructor
      · intro i
        unfold digit
        rw [Fin.val_ofNat, Nat.mod_eq_of_lt hs.1, hs.2.2]
        exact hd i
      · unfold owner
        rw [Fin.val_ofNat, Nat.mod_eq_of_lt hs.1]
        exact hs.2.1
    · simp [old, Bool.eq_false_iff.mpr win, updatedOwner, hd, ho]
  · simp [old, updatedOwner, hd, ho]

end UT3
