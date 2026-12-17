import UT3.Kernel.Finale

/-! The first special move opens a second sending row. The second captures it. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Attack

variable {u : Plain} {i j k f g p a b c d t : Sq} {n : Nat} {A D S P : Sites}


structure Pre (u : Plain) (c d : Sq) (A S : Sites) : Prop where
  stock : Loaded u c d A (ordinary c d)
  protect : Clear u d
  mid : u.spot d 4 = 1
  full : emptyRow (slots u) 4
  sc : ∀ i, slots u c i ↔ A i ∨ S i
  sd : ∀ i, slots u d i ↔ ordinary c d i ∨ i=d ∨ (i=c ∧ size S=2)
  dc : size S = 1 → u.spot d c = 1
  aw : ∀ i, A i → ordinary c d i
  sp : ∀ i, S i → pair 4 d i
  pos : 0 < size S

theorem Pre.safe (h : Pre u c d A S) : (putO u c k).won false=false := by
  apply guard.safe (a:=4) (b:=c)
  intro i hi
  exact o_clear (h.stock.support h.protect i hi) hi.2

theorem Pre.choice (h : Pre u c d A S) (e : S k) :
    allows (putO u c k).active d := by
  rcases h.sp k e with eq|eq
  · subst k
    apply Or.inl
    rw [show (putO u c 4).active = _ from active_step u false c 4]
    apply aim_empty
    rw [holes_step]
    exact fun j v => h.full j v.1
  subst k
  exact allows_dest _ _ _

theorem Pre.normal (h : Pre u c d A S) (op : Opposite c d) (m : A k) :
    Pre (answer u c k k c) c d (without A k) S := by
  obtain ⟨nc,nd,cd⟩ := op.1
  obtain ⟨⟨k4,kc⟩,kd⟩ := h.aw k m
  have ns : ¬ S k := fun s => Or.elim (h.sp k s) k4 kd
  have st := h.stock.advance (k:=k) op notC
  rw [target,ite_eq_left (h.aw k m)] at st
  refine ⟨st,x_clear (o_clear h.protect (Ne.symm cd)),?_,?_,?_,?_,?_,fun i v => h.aw i v.1,h.sp,h.pos⟩
  · rw [answer,x_spot (Ne.symm kd),o_spot (Ne.symm cd),h.mid]
  · rw [two_slots]
    exact fun j v => h.full j v.1.1
  · intro i
    simp only [two_slots,erase,h.sc,without]
    grind
  · intro i
    simp [two_slots,erase,Ne.symm cd,Ne.symm kd,h.sd]
  intro z
  rw [answer,x_spot (Ne.symm kd),o_spot (Ne.symm cd),h.dc z]

theorem Pre.first (h : Pre u c d A S) (op : Opposite c d)
    (m : S k) (two : size S=2) :
    Pre (answer u c k d c) c d A (without S k) := by
  obtain ⟨nc,nd,cd⟩ := op.1
  have dec := drop m
  have na : ¬ A k := by
    intro z
    rcases h.sp k m with eq|eq
    · exact (h.aw k z).1.1 eq
    · exact (h.aw k z).2 eq
  refine ⟨h.stock.skip notC notD,x_clear (o_clear h.protect (Ne.symm cd)),
    ?_,?_,?_,?_,fun _ => x_mark _ _ _,h.aw,fun i e => h.sp i e.1,by omega⟩
  · rw [answer,x_keep nc,o_spot (Ne.symm cd),h.mid]
  · rw [two_slots]
    exact fun j v => h.full j v.1.1
  · intro i
    simp only [two_slots,erase,h.sc,without]
    grind
  intro i
  have one : size (without S k)=1 := by omega
  have co : ordinary c d i → i≠c := fun h => h.1.2
  simp only [two_slots,erase,h.sd,one]
  grind

theorem Pre.second (h : Pre u c d A S) (op : Opposite c d)
    (m : S k) (one : size S=1) :
    Post (answer u c k d d) c d A (ordinary c d) := by
  obtain ⟨nc,nd,cd⟩ := op.1
  have uniq (i : Sq) (v : S i) := (small_iff (S:=S)).mp (by omega) i k v m
  have na : ¬ A k := by
    intro z
    rcases h.sp k m with eq|eq
    · exact (h.aw k z).1.1 eq
    · exact (h.aw k z).2 eq
  refine ⟨h.stock.skip notC notD,?_,?_,?_,h.aw,fun _ v => v⟩
  · apply earns op (o_clear h.protect (Ne.symm cd))
    · rw [o_spot (Ne.symm cd),h.mid]
    rw [o_spot (Ne.symm cd),h.dc one]
  · intro i
    simp only [two_slots,erase,h.sc]
    grind
  intro i
  have do' : ordinary c d i → i≠d := fun h => h.2
  simp only [two_slots,erase,h.sd,one]
  grind

theorem pre (op : Opposite c d) (h : Pre u c d A S)
    (act : Active u c) (cnt : size A + size S + 5 = n) : Can (2*n) false u := by
  induction n generalizing A S u with
  | zero => omega
  | succ n ih =>
    obtain ⟨p,hp⟩ := pick h.pos
    have safe := (h.stock.support h.protect).safe
    apply forceO act safe ⟨p,(h.sc p).mpr (.inr hp)⟩
    intro k hk
    rcases (h.sc k).mp hk with m|m
    · have room := h.stock.room notC (h.aw k m) m
      rw [target,ite_eq_left (h.aw k m)] at room
      apply forceX h.safe (allows_dest u c k) room
      apply ih (h.normal op m) arrived
      have := drop m
      omega
    have room (i : Sq) (v : slots u d i) : slots (putO u c k) d i := by
      rw [o_slot]
      exact ⟨v,fun z => op.1.2.2 (Eq.symm z.1)⟩
    by_cases full : size S=2
    · apply forceX h.safe (h.choice m) (room c ((h.sd c).mpr (.inr (.inr ⟨rfl,full⟩))))
      apply ih (h.first op m full) arrived
      have := drop m
      omega
    have one : size S=1 := by
      have le := size_mono h.sp
      rw [num_pair op.1.2.1] at le
      have := h.pos
      omega
    apply forceX h.safe (h.choice m) (room d ((h.sd d).mpr (.inr (.inl rfl))))
    apply post op (h.second op m one) (.inl ⟨rfl,h.aw⟩) arrived
    rw [op.ordinary6]
    omega

end Attack
end
end UT3.Kernel
