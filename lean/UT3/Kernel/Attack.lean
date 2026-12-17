import UT3.Kernel.Start

/-! Positive direction. Work on the literal, cell-by-cell formulation of the rules. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical


namespace Attack

def slots (u : Plain) : Grid := fun i j => u.spot i j = 0
def Active (u : Plain) (i : Sq) := u.active = aim (slots u) i
def Clear (u : Plain) (i : Sq) := u.owns i = 0 ∨ u.owns i = 1
def guard (u : Plain) (a b : Sq) := ∀ i, others a b i → Clear u i

def putO (u : Plain) (f j : Sq) := u.play false (f,j)
def putX (u : Plain) (f j : Sq) := u.play true (f,j)
def answer (u : Plain) (f j i t : Sq) := putX (putO u f j) i t

variable {u : Plain} {i j k f g p a b c d t : Sq} {n : Nat}

theorem holes_step (u : Plain) (x : Bool) (i j : Sq) :
    slots (u.play x (i,j)) = erase (slots u) i j := by
  apply grid_eq
  intro q r
  unfold slots erase
  simp [Plain.play,color]
  split <;> cases x <;> simp_all

theorem active_step (u : Plain) (x : Bool) (i j : Sq) :
    Active (u.play x (i,j)) j := by
  have eq (v : Plain) (p : Sq) :
      emptyRow (slots v) p ↔ (squares.filter (fun k => v.spot p k == 0)).isEmpty = true := by
    simp [emptyRow,slots,List.filter_eq_nil_iff,all_sq]
  unfold Active aim
  rw [eq]
  simp [Plain.play]

theorem x_slot : slots (putX u i j) = erase (slots u) i j := holes_step u true i j
theorem o_slot : slots (putO u i j) = erase (slots u) i j := holes_step u false i j
theorem two_slots : slots (answer u f k i j) = erase (erase (slots u) f k) i j := by
  unfold answer
  rw [x_slot,o_slot]
theorem arrived : Active (answer u f k i j) j := active_step _ _ _ _

theorem allows_dest (u : Plain) (f k : Sq) : allows (putO u f k).active k := by
  rw [show (putO u f k).active = _ from active_step u false f k]
  unfold aim allows
  split <;> simp

theorem preserve_owner (u : Plain) (x : Bool) (i j p : Sq) (h : p≠i) :
    (u.play x (i,j)).owns p = u.owns p := by
  simp [Plain.play,h]

theorem o_other (ne : p≠f) : (putO u f k).owns p = u.owns p :=
  preserve_owner _ _ _ _ _ ne
theorem x_other (ne : p≠f) : (putX u f k).owns p = u.owns p :=
  preserve_owner _ _ _ _ _ ne
theorem o_clear (cl : Clear u p) (ne : p≠f) : Clear (putO u f k) p := by
  simpa only [Clear,o_other ne] using cl
theorem x_clear (cl : Clear u p) : Clear (putX u f k) p := by
  by_cases ne : p≠f
  · simpa only [Clear,x_other ne] using cl
  have hp : p=f := by grind
  subst p
  rcases cl with z|z <;> simp [Clear,putX,Plain.play,color,z] <;> grind

theorem o_protect (cl : u.owns p=1) : (putO u f k).owns p=1 := by
  simp [putO,Plain.play,cl]
theorem x_protect (cl : u.owns p=1) : (putX u f k).owns p=1 := by
  simp [putX,Plain.play,cl]

theorem guard.safe (h : guard u a b) : u.won false = false := by
  apply Bool.eq_false_iff.mpr
  intro hO
  obtain ⟨l,hl,ok⟩ := List.any_eq_true.mp hO
  simp [color] at ok
  apply noLine.pair a b l hl
  intro i hi
  have own : u.owns i=2 := by unfold touches at hi; grind
  apply Classical.byContradiction
  intro bad
  have clean := h i (by unfold pair at bad; unfold others; grind)
  unfold Clear at clean
  grind

theorem legal : (i,j) ∈ u.moves ↔ allows u.active i ∧ slots u i j := by
  cases h : u.active <;> simp [Plain.moves,h,allows,slots,all_sq] <;> grind

theorem forceX (safe : u.won false=false) (per : allows u.active i) (open1 : slots u i j)
    (next : Can (2*n) false (putX u i j)) : Can (2*n+1) true u := by
  have hm := legal.mpr ⟨per,open1⟩
  rw [Can]
  exact Or.inr ⟨safe,List.ne_nil_of_mem hm,(i,j),hm,next⟩

theorem forceO (act : Active u f) (safe : u.won false=false) (space : ∃ j, slots u f j)
    (next : ∀ k, slots u f k → Can (2*n+1) true (putO u f k)) :
    Can (2*(n+1)) false u := by
  obtain ⟨j,hj⟩ := space
  have a := act.trans (aim_open hj)
  have hm := legal.mpr ⟨Or.inr a,hj⟩
  rw [Nat.mul_succ,Can]
  refine Or.inr ⟨safe,List.ne_nil_of_mem hm,?_⟩
  simp only [Bool.false_eq_true,↓reduceIte]
  rintro ⟨i,k⟩ mem
  obtain ⟨allow,free⟩ := legal.mp mem
  rw [a,allows_some] at allow
  subst i
  exact next k free

def ordinary (c d : Sq) := outer 4 c d
def Opposite (c d : Sq) : Prop :=
  different 4 c d ∧
  (∃ l ∈ lines, ∀ i, touches l i → trio c 4 d i) ∧
  (∀ z : Sq, ∃ l ∈ lines, ∀ i, touches l i → i=d ∨ ordinary c d i ∧ i≠z)

set_option synthInstance.maxSize 1000 in
set_option maxHeartbeats 4000000 in
theorem axis : ∀ c : Sq, c≠4 → ∃ d : Sq, Opposite c d := by
  unfold Opposite different touches trio ordinary outer others
  decide +kernel

theorem Opposite.ordinary6 (h : Opposite c d) : size (ordinary c d) = 6 :=
  num_outer h.1

theorem earns (op : Opposite c d) (clear : Clear u i)
    (x4 : u.spot i 4 = 1) (xc : u.spot i c = 1) :
    (putX u i d).owns i = 1 := by
  obtain ⟨l,hl,sub⟩ := op.2.1
  let r := fun j => if j=d then 1 else u.spot i j
  have good (j : Sq) (hj : touches l j) : r j=1 := by
    have m := sub j hj
    unfold r
    unfold trio at m
    grind
  have win : aligns (fun j => r j == 1) = true := by
    apply List.any_eq_true.mpr
    obtain ⟨w1,w2,w3⟩ := (touch_three l (P:=fun j => r j=1)).mp good
    exact ⟨l,hl,by simp [w1,w2,w3]⟩
  rcases clear with z|z
  · unfold r at win
    simp [putX,Plain.play,z,color,win]
  · exact x_protect z

theorem o_spot (ne : p≠f) : (putO u f k).spot p i = u.spot p i := by
  simp [putO,Plain.play,ne]
theorem x_spot (ne : p≠f) : (putX u f k).spot p i = u.spot p i := by
  simp [putX,Plain.play,ne]
theorem x_mark (u : Plain) (i j : Sq) : (putX u i j).spot i j=1 := by
  simp [putX,Plain.play,color]
theorem x_keep (ne : i≠k) : (putX u f k).spot p i = u.spot p i := by
  simp [putX,Plain.play,ne]

/-- A and D list ordinary destinations still available in each sending row. -/
structure Loaded (u : Plain) (c d : Sq) (A D : Sites) : Prop where
  clear : ∀ i, ordinary c d i → Clear u i
  fixed : ∀ i, ordinary c d i → u.spot i 4=1
  vacantD : ∀ i, ordinary c d i → A i ∨ D i → slots u i d
  vacantC : ∀ i, ordinary c d i → A i → D i → slots u i c
  ownsC : ∀ i, ordinary c d i → ¬(A i ∧ D i) → u.spot i c=1
  won : ∀ i, ordinary c d i → ¬A i → ¬D i → u.owns i=1

variable {A D : Sites}

theorem Loaded.swap (h : Loaded u c d A D) : Loaded u c d D A :=
  ⟨h.clear,h.fixed,fun i hi v => h.vacantD i hi v.symm,
    fun i hi d a => h.vacantC i hi a d,fun i hi v => h.ownsC i hi (fun z => v z.symm),
    fun i hi d a => h.won i hi a d⟩

theorem Loaded.finish (l : Loaded u c d A D) (op : Opposite c d)
    (ownD : u.owns d=1) (cnt : size A + size D ≤ 1) : u.won true = true := by
  have us := union_bound A D
  have one := (small_iff (S:=fun i => A i ∨ D i)).mp (by omega)
  obtain ⟨z,free⟩ : ∃ z : Sq, ∀ i, i≠z → ¬A i ∧ ¬D i := by
    by_cases some : ∃ j, A j ∨ D j
    · obtain ⟨z,m⟩ := some
      exact ⟨z,fun i ne => ⟨fun h => ne (one i z (.inl h) m),fun h => ne (one i z (.inr h) m)⟩⟩
    · exact ⟨0,by grind⟩
  obtain ⟨r,hr,cover⟩ := op.2.2 z
  have all (i : Sq) (hi : touches r i) : u.owns i=1 := by
    rcases cover i hi with eq|⟨v,ne⟩
    · exact eq.symm ▸ ownD
    exact l.won i v (free i ne).1 (free i ne).2
  obtain ⟨s1,s2,s3⟩ := (touch_three r (P:=fun i => u.owns i=1)).mp all
  exact List.any_eq_true.mpr ⟨r,hr,by simp [s1,s2,s3,color]⟩

theorem Loaded.support (l : Loaded u c d A D) (cd : Clear u d) :
    guard u 4 c := by
  intro i hi
  by_cases eq : i=d
  · exact eq.symm ▸ cd
  exact l.clear i ⟨hi,eq⟩

theorem Loaded.skip (l : Loaded u c d A D) (f0 : ¬ordinary c d f)
    (g0 : ¬ordinary c d g) : Loaded (answer u f k g t) c d A D := by
  have n1 (i : Sq) (hi : ordinary c d i) : i≠f := by grind
  have n2 (i : Sq) (hi : ordinary c d i) : i≠g := by grind
  refine ⟨fun i hi => x_clear (o_clear (l.clear i hi) (n1 i hi)),?_,?_,?_,?_,?_⟩
  · intro i hi
    rw [answer,x_spot (n2 i hi),o_spot (n1 i hi),l.fixed i hi]
  · intro i hi v
    simp only [two_slots,erase,n1 i hi,n2 i hi,l.vacantD i hi v]
    simp
  · intro i hi e1 e2
    simp [two_slots,erase,n1 i hi,n2 i hi,l.vacantC i hi e1 e2]
  · intro i hi v
    rw [answer,x_spot (n2 i hi),o_spot (n1 i hi),l.ownsC i hi v]
  · intro i hi e1 e2
    rw [answer,x_other (n2 i hi),o_other (n1 i hi),l.won i hi e1 e2]

def target (D : Sites) (c d k : Sq) : Sq := if D k then c else d

theorem Loaded.room (l : Loaded u c d A D) (f0 : ¬ordinary c d f)
    (hk : ordinary c d k) (ak : A k) : slots (putO u f k) k (target D c d k) := by
  have kf : k≠f := by grind
  simp only [o_slot,erase,target,kf]
  split
  · exact ⟨l.vacantC k hk ak (by assumption),by simp⟩
  · exact ⟨l.vacantD k hk (.inl ak),by simp⟩

theorem Loaded.advance (l : Loaded u c d A D) (op : Opposite c d)
    (f0 : ¬ordinary c d f) :
    Loaded (answer u f k k (target D c d k)) c d (without A k) D := by
  have ne (i : Sq) (hi : ordinary c d i) : i≠f := by grind
  obtain ⟨nc,nd,cd⟩ := op.1
  refine ⟨fun i hi => x_clear (o_clear (l.clear i hi) (ne i hi)),?_,?_,?_,?_,?_⟩
  · intro i hi
    have neq : 4 ≠ target D c d k := by unfold target; split <;> assumption
    rw [answer,x_keep neq,o_spot (ne i hi),l.fixed i hi]
  · intro i hi v
    rw [two_slots]
    exact ⟨⟨l.vacantD i hi (v.imp_left And.left),fun h => ne i hi h.1⟩,
      by unfold without at v; unfold target; grind⟩
  · intro i hi a e
    rw [two_slots]
    exact ⟨⟨l.vacantC i hi a.1 e,fun h => ne i hi h.1⟩,fun h => a.2 h.1⟩
  · intro i hi v
    by_cases ik : i=k
    · subst i
      by_cases e : D k
      · rw [answer,target,ite_eq_left e,x_mark]
      rw [answer,target,ite_eq_right e,x_keep cd,o_spot (ne k hi),l.ownsC k hi (by grind)]
    rw [answer,x_spot ik,o_spot (ne i hi),l.ownsC i hi (by unfold without at v; grind)]
  · intro i hi a e
    by_cases ik : i=k
    · subst i
      rw [answer,target,ite_eq_right e]
      apply earns op (o_clear (l.clear k hi) (ne k hi))
      · rw [o_spot (ne k hi),l.fixed k hi]
      rw [o_spot (ne k hi),l.ownsC k hi (by grind)]
    rw [answer,x_other ik,o_other (ne i hi),l.won i hi (by unfold without at a; grind) e]

end Attack
end
end UT3.Kernel
