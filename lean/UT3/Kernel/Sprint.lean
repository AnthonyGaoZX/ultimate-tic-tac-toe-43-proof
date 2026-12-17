import UT3.Kernel.Partial

/-! A completed meta-line by returning directly to d, at most once per remaining slot. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Attack

variable {u : Plain} {i j k f g p a b c d t : Sq} {n : Nat} {A D S P : Sites}


variable {l : Line}

/-- On row d there is a complete prospective line. Each of its unclaimed members is
one move away, and its destination is among the remaining slots on d. -/
structure Sprint (u : Plain) (c d : Sq) (R : Sites) (l : Line) : Prop where
  own : u.owns d=1
  safe : guard u 4 c
  exactD : ∀ i, slots u d i ↔ R i
  exits : ∀ i, R i → ordinary c d i ∧ slots u i d
  line : ∀ i, touches l i → u.owns i=1 ∨ R i ∧ u.spot i 4=1 ∧ u.spot i c=1

theorem Sprint.next (s : Sprint u c d D l) (op : Opposite c d) (m : D k) :
    Sprint (answer u d k k d) c d (without D k) l := by
  have hk := (s.exits k m).1
  have kd := hk.2
  refine ⟨x_protect (o_protect s.own),?_,?_,?_,?_⟩
  · intro i hi
    apply x_clear
    by_cases eq : i=d
    · subst i; exact .inr (o_protect s.own)
    exact o_clear (s.safe _ hi) eq
  · intro i
    simp [two_slots,erase,s.exactD,without,Ne.symm kd]
  · intro i hi
    obtain ⟨a,b⟩ := s.exits i hi.1
    rw [two_slots]
    exact ⟨a,⟨b,fun h => a.2 h.1⟩,fun h => hi.2 h.1⟩
  intro i hi
  rcases s.line i hi with done|⟨r,x4,xc⟩
  · exact .inl (x_protect (o_protect done))
  by_cases ik : i=k
  · subst i
    left
    apply earns op (o_clear (s.safe k hk.1) kd)
    · rw [o_spot kd,x4]
    rw [o_spot kd,xc]
  have ne := (s.exits i r).1.2
  right
  simp only [answer,x_spot ik,o_spot ne]
  exact ⟨⟨r,ik⟩,x4,xc⟩

theorem Sprint.go (s : Sprint u c d D l) (op : Opposite c d)
    (hl : l∈lines) (act : Active u d) (cnt : size D=n) : Can (2*n) false u := by
  induction n generalizing D u with
  | zero =>
    have win (i) (hi : touches l i) : u.owns i=1 := by
      rcases s.line i hi with done|⟨r,_⟩
      · exact done
      have := size_pos r
      omega
    obtain ⟨s1,s2,s3⟩ := (touch_three l (P:=fun i => u.owns i=1)).mp win
    exact List.any_eq_true.mpr ⟨l,hl,by simp [s1,s2,s3,color]⟩
  | succ n ih =>
    obtain ⟨p,hp⟩ := pick (S:=D) (by omega)
    apply forceO act s.safe.safe ⟨p,(s.exactD p).mpr hp⟩
    intro k hk
    have m := (s.exactD _).mp hk
    obtain ⟨o,v⟩ := s.exits _ m
    have safe : guard (putO u d k) 4 c := by
      intro i hi
      by_cases eq : i=d
      · subst i; exact .inr (o_protect s.own)
      exact o_clear (s.safe _ hi) eq
    apply forceX safe.safe (allows_dest u d k)
    · rw [o_slot]
      exact ⟨v,fun h => o.2 h.1⟩
    apply ih (s.next op m) arrived
    have := drop m
    omega

def ReadyLine (c d : Sq) (A : Sites) : Prop :=
  ∃ l ∈ lines, ∀ i, touches l i → i=d ∨ ordinary c d i ∧ ¬ A i

theorem Pre.sprint (h : Pre u c d A S) (op : Opposite c d)
    (m : S k) (one : size S=1) (ready : ReadyLine c d A) :
    Can 13 true (putO u c k) := by
  have step := h.second op m one
  obtain ⟨l,hl,line⟩ := ready
  have claim : Sprint (answer u c k d d) c d (ordinary c d) l := by
    refine ⟨step.wonD,step.stock.support (.inr step.wonD),step.sd,?_,?_⟩
    · intro i hi
      exact ⟨hi,step.stock.vacantD i hi (.inr hi)⟩
    intro i hi
    rcases line i hi with d0|⟨norm,gone⟩
    · subst i; exact .inl step.wonD
    exact .inr ⟨norm,step.stock.fixed i norm,step.stock.ownsC i norm (fun h => gone h.1)⟩
  have room : slots (putO u c k) d d := by
    rw [o_slot]
    exact ⟨(h.sd d).mpr (.inr (.inl rfl)),fun z => op.1.2.2 z.1.symm⟩
  exact forceX (n:=6) h.safe (h.choice m) room (claim.go op hl arrived op.ordinary6)

#print axioms Pre.sprint

end Attack
end
end UT3.Kernel
