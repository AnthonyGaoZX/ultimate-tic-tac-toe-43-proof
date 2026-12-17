import UT3.Kernel.Isolated

/-! If the two spots are not aligned, O can withstand an extra X move. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Far
open Attack

variable {a b c d i j k p q : Sq} {x : Bool} {n : Nat} {U W M : Sites} {v : Profile}
    {e : Grid} {g : Option Sq} {u : Plain}


theorem startTotal (k c b : Sq) : total k c b 0 0 = add k nilV := by
  funext i
  simp [total,inc]

theorem change_course (diff : different a b c) (sub : ∀ i, U i → others a b i)
    (uk : U k) (time : n = 5+size U)
    (O : Pursuit a b false n (erase (erase (circle a b U) b k) k c)
        (aim (erase (erase (circle a b U) b k) k c) c) (add k nilV)) :
    False := by
  have no : ¬Threat a (add k nilV) nilV := safe2 k k (by simp [add,nilV]; grind)
  have ab := diff.1
  have ac := diff.2.1
  have bc := diff.2.2
  have ka := (sub k uk).1
  have kb := (sub k uk).2
  have atK := sub k uk
  have atC : others a b c := ⟨Ne.symm ac,Ne.symm bc⟩
  have s := base_ok diff sub uk
  have cost := base_size diff sub uk
  have bound : size U ≤ 7 := Nat.le_trans (size_mono sub) (Nat.le_of_eq (num_others ab))
  let r := 7 - size U
  have count : size U + r = 7 := by unfold r; omega
  by_cases kc : k=c
  · subst c
    have reverse : erase (erase (circle a b U) b k) k k k b := by
      unfold erase circle edge wheel
      grind
    have space : erase (erase (erase (circle a b U) b k) k k) k b b a := by
      unfold erase circle edge
      grind
    have next := O.send no reverse ⟨a,space⟩
    have eq : erase (erase (erase (circle a b U) b k) k k) k b =
        edge (base a b k k U) b a := by
      apply grid_eq
      unfold base circle both erase edge
      grind
    rw [eq] at next
    rw [bit_false (show ¬k≠k by simp)] at cost
    have broken : Broken (base a b k k U) b k k :=
      ⟨by simp [base,both,erase],by simp⟩
    rw [← startTotal k k b] at next
    exact takeB (r:=r) s atK broken (by simp) (by omega) (by omega) next
  · have loop : erase (erase (circle a b U) b k) k c c c := by
      unfold erase circle edge wheel
      grind
    have space : erase (erase (erase (circle a b U) b k) k c) c c c k := by
      unfold erase circle edge wheel
      grind
    have next := O.send no loop ⟨k,space⟩
    have eq : erase (erase (erase (circle a b U) b k) k c) c c =
        corridor (base a b k c U) a b k c := by
      apply grid_eq
      unfold corridor base circle both erase edge wheel
      grind
    rw [eq] at next
    rw [bit_true kc] at cost
    have broken : Broken (base a b k c U) b c k :=
      ⟨by simp [base,both,erase],by simp [base,both,erase]⟩
    rw [← startTotal k c b] at next
    exact takeC (r:=r) s atK broken kc (by omega) (by omega) next

theorem round (ab : a≠b) (sub : ∀ i, U i → others a b i)
    (time : n = 6+size U)
    (O : Pursuit a b false n (circle a b U) (aim (circle a b U) b) nilV) : False := by
  induction n generalizing U with
  | zero => omega
  | succ n ih =>
    by_cases pos : 0 < size U
    · obtain ⟨k,uk⟩ := pick pos
      have ka := (sub k uk).1
      have kb := (sub k uk).2
      have bk : circle a b U b k := .inl (.inr (.inl ⟨rfl,uk⟩))
      have kb' : erase (circle a b U) b k k b :=
        ⟨.inl (.inr (.inr ⟨rfl,uk⟩)),by grind⟩
      have X := O.send safe0 bk ⟨b,kb'⟩
      obtain ⟨c,hc,next⟩ := X.at safe0
      by_cases cb : c=b
      · subst c
        have reply := next.free (.inr rfl)
        rw [erase_loop ab sub uk] at reply
        have t : n = 6 + size (without U k) := by
          have := drop_eq uk
          unfold without
          omega
        exact ih (fun i hi => sub i hi.1) t reply
      have ac : a≠c := by
        unfold erase circle edge wheel others at hc
        grind
      exact change_course ⟨ab,ac,Ne.symm cb⟩ sub uk (by omega) next.pay
    have empty : ∀ i, ¬ U i := fun i ui => pos (size_pos ui)
    have size0 := size_zero empty
    have move : circle a b U b a := .inr ⟨rfl,rfl⟩
    have tail := O.reply safe0 (.inr (aim_open move)) move
    have eq : erase (circle a b U) b a = clique (others a b) := by
      apply grid_eq
      unfold erase circle edge wheel clique others
      grind
    have dead : emptyRow (clique (others a b)) a := by simp [emptyRow,clique,others]
    rw [eq,aim_empty dead] at tail
    obtain ⟨w,⟨l,hl,hit⟩,i,cap⟩ := (ample_clique (n:=n+1) (num_others ab) (by omega)).spread _ tail.race
    have high := (hit l.1 (Or.inl rfl)).2
    have low := (cap l.1 (by simp)).1
    unfold nilV at high
    omega

theorem establish {u : Board} (ap : Apart a b)
    (s : Sent u a (others a b) b) :
    Fits (view u) a b nilV := by
  have bound (i : Sq) : ¬ (view u).owns i=1 := by
    intro h
    have z := owner_zero (z:=u.atF i) h
    have p := (s.gap i).1
    unfold charge at p
    omega
  refine ⟨ap,?_,fun i hi => (bound _ hi).elim,?_⟩
  · intro j
    have h : ¬ grid u a j := by rw [s.layout]; unfold track others; grind
    exact mt (grid_iff _ _ _).mpr h
  intro i ia
  have eq : size (paid (view u) a b i) = 0 := by
    apply size_zero
    rintro j ⟨h,m⟩
    have emp : grid u i j := by
      rw [s.layout]
      unfold track others
      unfold others at h
      grind
    have z := (grid_iff _ _ _).mp emp
    change digit (u.atF i) j = 1 at m
    omega
  exact Nat.le_of_eq eq

theorem rejectBB {u : Board} (ap : Apart a b) (s : Sent u a (others a b) b)
    (leg : (b,b) ∈ u.moves) (play : Force 27 false (u.play true (b,b))) : False := by
  have fit := establish ap s
  have slots0 : slots (view u) = grid u := by
    apply grid_eq
    intro i j
    exact (grid_iff u i j).symm
  have op : slots (view u) b b := by rw [slots0]; exact ((move_iff _ _ _).mp leg).2
  have good : Fits (putX (view u) b b) a b nilV :=
    fit.attack op (fun _ => Nat.le_refl _) (fun z => (z.2 rfl).elim)
  have eq : slots (putX (view u) b b) = circle a b (others a b) := by
    rw [x_slot,slots0,s.layout]
    apply grid_eq
    have := ap.1
    unfold erase circle wheel edge track others
    grind
  rw [plain_equiv,view_play leg] at play
  apply round ap.1 (U:=others a b) (fun _ h => h) (n:=13) (by rw [num_others ap.1])
  exact ⟨_,good,eq,by rw [← eq]; exact active_step _ _ _ _,play⟩

end Far
end
end UT3.Kernel
