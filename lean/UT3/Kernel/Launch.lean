import UT3.Kernel.Special

/-! Opening with the central double and returning to field 4 until its last hole is filled. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Attack

variable {u : Plain} {i j k f g p a b c d t : Sq} {n : Nat} {A D S P : Sites}


structure Launch (u : Plain) (P : Sites) : Prop where
  layout : slots u = blankNet 4 P
  miss4 : ¬P 4
  clean : ∀ i, i≠4 → Clear u i
  mid : ∀ i, P i → u.spot i 4=1

theorem Launch.safe (h : Launch u P) : u.won false=false :=
  guard.safe (a:=4) (b:=4) fun i hi => h.clean i hi.1

theorem Launch.protect (h : Launch u P) : (putO u 4 k).won false=false :=
  guard.safe (a:=4) (b:=4) fun i hi => o_clear (h.clean i hi.1) hi.1

theorem Launch.at4 (h : Launch u P) (i : Sq) :
    slots u 4 i ↔ i≠4 ∧ ¬ P i := by
  rw [h.layout]
  simp [blankNet,h.miss4]

theorem Launch.react (h : Launch u P) (m : slots u 4 k) (i : Sq) :
    slots (putO u 4 k) k i := by
  obtain ⟨nk,pk⟩ := (h.at4 _).mp m
  simp [o_slot,h.layout,erase,blankNet,nk,pk]

theorem Launch.again (h : Launch u P) (m : slots u 4 k) :
    Launch (answer u 4 k k 4) (expand P k) := by
  obtain ⟨nk,pk⟩ := (h.at4 _).mp m
  refine ⟨?_,fun v => Or.elim v h.miss4 (Ne.symm nk),fun i hi => x_clear (o_clear (h.clean i hi) hi),?_⟩
  · rw [two_slots,h.layout]
    apply grid_eq
    unfold erase blankNet expand
    grind
  intro i hi
  rcases hi with hi|eq
  · have ni : i≠4 := by intro z; subst i; exact h.miss4 hi
    rw [answer,x_spot (show i≠k by grind),o_spot ni,h.mid i hi]
  subst i
  exact x_mark _ _ _

theorem all_seven (miss4 : ¬ P 4) (nc : c≠4) (pc : ¬P c) (cnt : size P = 7) :
    ∀ i, P i ↔ others 4 c i := by
  have sub : ∀ i, P i → others 4 c i := by unfold others; grind
  intro i
  refine ⟨sub i,?_⟩
  intro hi
  apply Classical.byContradiction
  intro bad
  have q := size_mono (S:=expand P i) (T:=others 4 c) (by unfold expand; grind)
  rw [num_others (Ne.symm nc)] at q
  have more : size (expand P i) = size P + 1 := insert_eq bad
  omega

theorem Launch.last (h : Launch u P) (m : slots u 4 c)
    (op : Opposite c d) (cnt : size P=7) :
    Pre (answer u 4 c c c) c d (ordinary c d) (pair 4 d) := by
  obtain ⟨nc,nd,cd⟩ := op.1
  have pc := ((h.at4 c).mp m).2
  have eq := all_seven h.miss4 (Ne.symm nc) pc cnt
  have dc : others 4 c d := ⟨Ne.symm nd,Ne.symm cd⟩
  have clean (i : Sq) (hi : others 4 c i) : Clear (answer u 4 c c c) i :=
    x_clear (o_clear (h.clean i hi.1) hi.1)
  have mid (i : Sq) (hi : others 4 c i) : (answer u 4 c c c).spot i 4=1 := by
    rw [answer,x_spot hi.2,o_spot hi.1,h.mid i ((eq i).mpr hi)]
  have open' (i j : Sq) (hi : others 4 c i) (hj : j ≠ 4) : slots (answer u 4 c c c) i j := by
    simp [two_slots,h.layout,erase,blankNet,hi.1,hi.2,hj]
  have two := num_pair nd
  refine ⟨?_,clean d dc,mid d dc,?_,?_,?_,by omega,fun _ v => v,fun _ v => v,by omega⟩
  · refine ⟨fun i v => clean i v.1,fun i v => mid i v.1,
      fun i v _ => open' i d v.1 (Ne.symm nd),fun i v _ _ => open' i c v.1 (Ne.symm nc),
      fun i v z => False.elim (z ⟨v,v⟩),fun i v z => False.elim (z v)⟩
  · rw [two_slots,h.layout]
    unfold emptyRow blankNet erase
    intro i
    have spec := eq i
    unfold others at spec
    grind
  · intro i
    simp only [two_slots,h.layout,erase,blankNet,ordinary,outer,others,pair]
    grind
  intro i
  have pd := (eq d).mpr dc
  simp only [two_slots,h.layout,erase,blankNet,ordinary,outer,others,two]
  grind

theorem launch (h : Launch u P) (act : Active u 4)
    (count : n + size P = 21) (le : size P ≤ 7) : Can (2*n) false u := by
  induction n generalizing u P with
  | zero => omega
  | succ n ih =>
    have eight : size (fun i : Sq => i≠4) = 8 := by
      have q := complement (fun i => i=4)
      have one : size (fun i => i=4) = 1 := bit_unit 4
      rw [one] at q
      exact Nat.add_left_cancel (show 1 + size (fun i : Sq => i≠4) = 1 + 8 from q)
    obtain ⟨p,hp⟩ := choose_outside (S:=fun i : Sq => i≠4) (T:=P) (by omega)
    apply forceO act h.safe ⟨p,(h.at4 _).mpr hp⟩
    intro k hk
    obtain ⟨nk,pk⟩ := (h.at4 k).mp hk
    by_cases eq : size P=7
    · obtain ⟨d,op⟩ := axis k nk
      apply forceX h.protect (allows_dest u 4 k) (h.react hk k)
      apply pre op (h.last hk op eq) arrived
      rw [num_pair op.1.2.1,op.ordinary6]
      omega
    have more : size (expand P k) = size P + 1 := insert_eq pk
    apply forceX h.protect (allows_dest u 4 k) (h.react hk 4)
    exact ih (h.again hk) arrived (by omega) (by omega)

theorem begin44 : Can 42 false (putX start 4 4) := by
  have h : Launch (putX start 4 4) vacantSet := by
    refine ⟨?_,by simp [vacantSet],?_,by simp [vacantSet]⟩
    · rw [x_slot]
      apply grid_eq
      simp [slots,start,erase,blankNet,vacantSet]
    intro i hi
    exact x_clear (Or.inl rfl)
  exact launch (n:=21) h (active_step start true 4 4) (by rw [show size vacantSet=0 from size_none])
    (by rw [show size vacantSet=0 from size_none]; decide)

theorem win : Can 43 true start :=
  forceX (n:=21) (i:=4) (j:=4) (by decide +kernel) (Or.inl rfl) rfl begin44

end Attack
end
end UT3.Kernel
