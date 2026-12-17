import UT3.Kernel.Middle

/-! Until the first failure to return to b, O may choose any unspent ordinary exit. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical


def base (a b k c : Sq) (U : Sites) :=
  erase (both (both (wheel a b U) b k) k c) c c
def circle (a b : Sq) (U : Sites) := edge (wheel a b U) b a

variable {a b c k : Sq} {n : Nat} {U : Sites} {P : Goal}

theorem base_ok (diff : different a b c) (sub : ∀ i, U i → others a b i)
    (uk : U k) : Arena (base a b k c U) a b c := by
  have ab := diff.1
  have ca := Ne.symm diff.2.1
  have kb := (sub k uk).2
  have na : ¬U a := fun h => (sub _ h).1 rfl
  have nb : ¬U b := fun h => (sub _ h).2 rfl
  apply Arena.make diff
  · have start : Sym (wheel a b U) := by unfold Sym wheel; grind
    have pre := (start.both b k).both k c
    intro i j
    have := pre i j
    change (_ ∧ ¬_) ↔ (_ ∧ ¬_)
    grind
  · unfold base emptyRow both wheel erase others
    grind
  · unfold base both wheel erase others
    grind
  · simp [base,erase]
  · intro i j hi hj
    unfold base both erase wheel
    exact ⟨⟨⟨⟨⟨.inl ⟨hi.1,hj.1⟩, fun z => hi.1.2 z.1⟩,fun z => hj.1.2 z.2⟩,
      fun z => hj.2 z.2⟩, fun z => hi.2 z.1⟩,fun z => hi.2 z.1⟩

theorem base_size (diff : different a b c) (sub : ∀ i, U i → others a b i)
    (uk : U k) :
    outlay (base a b k c U) a b c + bit (k≠c) = 5 + size U := by
  have be := base_ok diff sub uk
  have cb := Ne.symm diff.2.2
  have ka := (sub k uk).1
  have kb := (sub k uk).2
  have na : ¬U a := fun h => (sub _ h).1 rfl
  have nb : ¬U b := fun h => (sub _ h).2 rfl
  rw [be.tickets]
  have first : size (base a b k c U b) + 1 = size U := by
    have eq : size (base a b k c U b) = size (fun i => U i ∧ i≠k) := by
      apply size_eq
      intro i
      unfold base both erase wheel others
      grind
    rw [eq,drop_eq uk]
  have second : supply (base a b k c U) (outer a b c) c + bit (k≠c) = 6 := by
    have eq : supply (base a b k c U) (outer a b c) c =
        size (fun i => outer a b c i ∧ i≠k) := by
      apply size_eq
      have ca := Ne.symm diff.2.1
      unfold outer base both erase wheel others
      grind
    have mem : (outer a b c k) = (k≠c) := propext (and_iff_right (sub k uk))
    have x := size_decomp (outer a b c) k
    rw [mem,be.six] at x
    rw [eq]
    exact x
  omega

theorem erase_loop (ne : a≠b) (sub : ∀ i, U i → others a b i)
    (uk : U k) :
    erase (erase (circle a b U) b k) k b = circle a b (without U k) := by
  have ka := (sub k uk).1
  have kb := (sub k uk).2
  apply grid_eq
  unfold circle edge wheel erase without others
  grind

theorem change_course (diff : different a b c) (sub : ∀ i, U i → others a b i)
    (uk : U k) (time : n ≤ 4+size U)
    (O : Replies n (erase (erase (circle a b U) b k) k c)
        (aim (erase (erase (circle a b U) b k) k c) c) (shift P k)) :
    ∃ v, P v ∧ Mid a b U v := by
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
    have next := O.next reverse ⟨a,space⟩
    have eq : erase (erase (erase (circle a b U) b k) k k) k b =
        edge (base a b k k U) b a := by
      apply grid_eq
      unfold base circle both erase edge
      grind
    rw [eq] at next
    rw [bit_false (show ¬k≠k by simp)] at cost
    apply mid_b (n:=n) (j:=0) s sub uk count (by simp) (by simp) (by omega) (by omega)
    rw [wait_zero]
    exact next
  · have loop : erase (erase (circle a b U) b k) k c c c := by
      unfold erase circle edge wheel
      grind
    have space : erase (erase (erase (circle a b U) b k) k c) c c c k := by
      unfold erase circle edge wheel
      grind
    have next := O.next loop ⟨k,space⟩
    have eq : erase (erase (erase (circle a b U) b k) k c) c c =
        corridor (base a b k c U) a b k c := by
      apply grid_eq
      unfold corridor base circle both erase edge wheel
      grind
    rw [eq] at next
    rw [bit_true kc] at cost
    have miss1 : ¬base a b k c U c k := by simp [base,both,erase]
    have miss2 : ¬base a b k c U k b := by simp [base,both,erase]
    exact mid_c s sub uk count kc miss1 miss2 (by omega) (by omega) next

theorem round (ab : a≠b) (centre : a=4 ∨ b=4) (sub : ∀ i, U i → others a b i)
    (time : n = 5+size U) :
    Defend n (circle a b U) (aim (circle a b U) b) (Mid a b U) := by
  induction n generalizing U with
  | zero =>
    intro P O
    exact ⟨nilV,O.1 rfl,mid_stop a b U⟩
  | succ n ih =>
    intro P O
    by_cases pos : 0 < size U
    · obtain ⟨k,uk⟩ := pick pos
      have ka := (sub k uk).1
      have kb := (sub k uk).2
      have bk : circle a b U b k := .inl (.inr (.inl ⟨rfl,uk⟩))
      have kb' : erase (circle a b U) b k k b :=
        ⟨.inl (.inr (.inr ⟨rfl,uk⟩)),by grind⟩
      have X := O.next bk ⟨b,kb'⟩
      rcases X.at with stop|⟨c,hc,reply⟩
      · exact ⟨nilV,stop,mid_stop a b U⟩
      by_cases cb : c=b
      · subst c
        rw [erase_loop ab sub uk] at reply
        have t : n = 5 + size (without U k) := by
          have := drop_eq uk
          unfold without
          omega
        have back : ∀ i, without U k i → others a b i := fun i hi => sub i hi.1
        obtain ⟨v,hv,s⟩ := ih back t _ reply
        exact ⟨add k v,hv,s.back uk kb⟩
      have ac : a≠c := by
        unfold erase circle edge wheel others at hc
        grind
      exact change_course ⟨ab,ac,Ne.symm cb⟩ sub uk (by omega) reply
    · have empty : ∀ i, ¬ U i := fun i ui => pos (size_pos ui)
      have size0 := size_zero empty
      have tail := O.here (r:=a) (Or.inr ⟨rfl,rfl⟩)
      have eq : erase (circle a b U) b a = clique (others a b) := by
        apply grid_eq
        unfold erase circle edge wheel clique others
        grind
      have dead : emptyRow (clique (others a b)) a := by simp [emptyRow,clique,others]
      rw [eq,aim_empty dead] at tail
      have stop : n=4 := by omega
      subst n
      obtain ⟨v,hv,good⟩ := seven ab centre _ tail
      refine ⟨v,hv,good.sub ?_⟩
      intro i
      grind

end
end UT3.Kernel
