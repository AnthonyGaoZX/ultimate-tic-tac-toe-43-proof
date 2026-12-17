import UT3.Kernel.Choice

/-! Visit only a prefix of the routing game. The unfinished line must fit the remaining time. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical


variable {u w : Board} {n t : Nat} {i j : Sq} {v : Profile} {T : Sites}

def Left (u : Board) (t : Nat) (v : Profile) : Prop :=
  ∃ l ∈ lines, triple (fun i => charge u i - v i) l ≤ t

theorem Left.imply (a : Left w t v) {v' : Profile}
    (h : ∀ i, charge u i - v' i ≤ charge w i - v i) : Left u t v' := by
  obtain ⟨l,hl,b⟩ := a
  refine ⟨l,hl,?_⟩
  have x := h l.1
  have y := h l.2.1
  have z := h l.2.2
  simp only [triple] at b ⊢
  omega

theorem Left.x (a : Left (u.play true (i,j)) t v) (leg : (i,j) ∈ u.moves) :
    Left u t (add i v) := by
  apply a.imply
  intro p
  have l := cost_step leg true p
  by_cases e : p=i <;> simp [add,e] at l ⊢ <;> omega

theorem Left.o (a : Left (u.play false (i,j)) t v) (leg : (i,j) ∈ u.moves) :
    Left u t v := by
  apply a.imply
  intro p
  have l := cost_step leg false p
  simp at l
  omega

theorem Left.done (win : u.won true=true) : Left u t nilV := by
  obtain ⟨l,hl,h⟩ := won_cost win
  exact ⟨l,hl,by simp [nilV,h]⟩

theorem Left.now {m : Nat} {x : Bool} (h : Force m x u) (time : quota m x ≤ t) :
    Left u t nilV := by
  obtain ⟨l,hl,h⟩ := h.afford
  exact ⟨l,hl,by simp [nilV,triple] at h ⊢; omega⟩

theorem prefix_step
    (ih : ∀ {w}, Force (2*(n+t)) true w → Race n (grid w) w.active (Left w t))
    (leg : (i,j) ∈ u.moves)
    (h : Force (2*(n+t)+1) false (u.play true (i,j))) :
    Race (n+1) (grid u) (some i) (Left u t) := by
  rw [Race]
  right
  refine ⟨i,j,.inr rfl,((move_iff _ _ _).mp leg).2,?_,?_⟩
  · intro e
    subst n
    exact (Left.now h (by simp [quota]; omega : quota _ false ≤ t)).x leg
  rw [← grid_play leg true,← next_active]
  intro q r hq qr
  have l := (move_iff _ q r).mpr ⟨hq,qr⟩
  rw [← grid_play l false, ← next_active]
  by_cases win : (u.play true (i,j)).won true=true
  · have ok : shift (Left u t) i nilV := (Left.done win).x leg
    cases n <;> rw [Race]
    · exact ok
    exact Or.inl ok
  exact (ih (force_send h win hq qr)).mono fun _ a => (a.o l).x leg

theorem prefix_race (h : Force (2*(n+t)) true u) :
    Race n (grid u) u.active (Left u t) := by
  induction n generalizing u with
  | zero => exact Left.now h (by simp [quota];omega)
  | succ n ih =>
    by_cases win : u.won true=true
    · rw [Race]
      exact Or.inl (Left.done win)
    rw [show 2*(n+1+t) = 2*(n+t)+1+1 by omega] at h
    obtain ⟨i,j,allow,m,next⟩ := force_take h win
    have link := prefix_step (n:=n) (t:=t) ih ((move_iff _ _ _).mpr ⟨allow,m⟩) next
    rcases link.at with done|⟨p,ip,rest⟩
    · exact Or.inl done
    exact Or.inr ⟨i,p,allow,ip,rest⟩

theorem Ample.two (a : Ample (n+1) (grid u) T (fun _ => False))
    (basic : ∀ i, 1 ≤ charge u i) (cold : ∀ i, T i → 2 ≤ charge u i) :
    ¬Force (2*(n+3)) true u := by
  intro h
  rw [show 2*(n+3) = 2*(n+2)+1+1 by omega] at h
  obtain ⟨i,j,allow,open1,next⟩ := force_take h (no_x_win basic)
  have leg := (move_iff _ _ _).mpr ⟨allow,open1⟩
  by_cases ti : T i
  · have game := prefix_step (n:=n) (t:=2) prefix_race leg next
    obtain ⟨v,⟨l,hl,b⟩,cap⟩ := (a.omit i).go (i:=i) (by simp [without]) _ game
    have high (p) : 1 ≤ charge u p - v p := by
      obtain ⟨bo,more⟩ := cap p (by simp)
      by_cases tp : T p
      · have := cold p tp
        omega
      have z := more (by grind) (fun y => tp y.1)
      have := basic p
      omega
    have x := high l.1
    have y := high l.2.1
    have z := high l.2.2
    simp only [triple] at b
    omega
  have game := prefix_step (n:=n+1) (t:=1) prefix_race leg next
  obtain ⟨v,⟨l,hl,b⟩,cap⟩ := a.go ti _ game
  have high (p) : 1 ≤ charge u p - v p + (if p=i then 1 else 0) := by
    obtain ⟨bo,more⟩ := cap p (by simp)
    by_cases tp : T p
    · have := cold p tp
      omega
    have := basic p
    by_cases eq : p=i
    · rw [ite_eq_left eq]; omega
    have := more eq tp
    omega
  have x := high l.1
  have y := high l.2.1
  have z := high l.2.2
  have one := one_cell l hl i
  simp only [triple] at b
  omega

#print axioms Ample.two

end
end UT3.Kernel
