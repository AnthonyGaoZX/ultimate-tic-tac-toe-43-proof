import UT3.Kernel.ReserveExit

/-! A free X after O plays b4. A move from one outside field to another distinct outside field cannot preserve turn 43. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Late
open Prefix Shift

variable {a b c d f i j k p q r : Sq} {m n : Nat} {T I W P M U S D : Sites} {v : Profile}
    {e w : Grid} {g : Option Sq} {B : Goal} {u : Board} {path : List Sq}

def turnNet (a b i j : Sq) (U : Sites) := erase (both (wheel a b U) i j) j j

theorem paired (h : ∀ i, U i → others a b i) (ab : a≠b)
    (hi : others a b i) (hj : others a b j) (ij : i≠j) :
    Arena (turnNet a b i j U) a b j ∧
    outlay (turnNet a b i j U) a b j = size U + 5 := by
  unfold others at hi hj
  have d : different a b j := ⟨ab,Ne.symm hj.1,Ne.symm hj.2⟩
  have na : ¬U a := fun x => (h _ x).1 rfl
  have nb : ¬U b := fun x => (h _ x).2 rfl
  have s : Arena (turnNet a b i j U) a b j := by
    apply Arena.make d
    · have clean : Sym (wheel a b U) := by unfold Sym wheel;grind
      intro k q
      have := clean.both i j k q
      unfold turnNet erase
      grind
    · unfold emptyRow turnNet both erase wheel others
      grind
    · unfold turnNet both erase wheel others
      grind
    · simp [turnNet,erase]
    · intro k q hk hq
      unfold outer others at hk hq
      unfold turnNet both erase wheel others
      grind
  refine ⟨s,?_⟩
  rw [s.tickets]
  have f : turnNet a b i j U b = U := by
    funext k
    apply propext
    unfold turnNet both erase wheel others
    grind
  have s2 : supply (turnNet a b i j U) (outer a b j) j = size (without (outer a b j) i) := by
    apply size_eq
    unfold turnNet without outer both erase wheel others
    grind
  have card := drop_eq (S:=outer a b j) (p:=i) ⟨hi,ij⟩
  rw [num_outer d] at card
  rw [f,s2]
  unfold without
  omega

theorem across (h : ∀ i, U i → others a b i) (ab : a≠b)
    (hi : others a b i) (hj : others a b j) (ij : i≠j)
    (time : n ≤ 5 + size U) :
    Defend n (erase (wheel a b U) i j) (aim (erase (wheel a b U) i j) j)
      (fun v => Mid a b U (add i v)) := by
  obtain ⟨q,num⟩ := paired h ab hi hj ij
  let w := turnNet a b i j U
  have loop : erase (wheel a b U) i j j j := ⟨.inl ⟨hj,hj⟩,by grind⟩
  have space : erase (erase (wheel a b U) i j) j j j i :=
    ⟨⟨.inl ⟨hj,hi⟩,by grind⟩,by grind⟩
  have eq : erase (erase (wheel a b U) i j) j j = edge w j i := by
    apply grid_eq
    unfold edge w turnNet both erase wheel
    grind
  have ji : ¬w j i := by simp [w,turnNet,both,erase]
  intro B reply
  have next := reply.next loop ⟨i,space⟩
  rw [eq] at next
  rcases leave (Ne.symm ij) q.cc ji (fun k => (q.sym _ _).mp) next with
    ⟨v,hv,cap⟩|⟨D,sub,le,tail⟩
  · refine ⟨v,hv,(noLine.pair i j).sub ?_⟩
    intro x hx
    by_cases xi : x=i
    · exact .inl xi
    by_cases xj : x=j
    · exact .inr xj
    rw [add_other xi,cap x xj] at hx
    grind
  have s := q.clipRight D
  have t := q.countRight sub
  have bit := bit_le (clip w j D b j)
  have quota : n-(size D+1) ≤ supply (clip w j D) (outer a b j) b +
      supply (clip w j D) (outer a b j) j := by
    unfold w at bit ⊢
    unfold outlay costed at num t
    omega
  obtain ⟨v,hv,cap⟩ := s.toCore.common_at (p:=i) (.inr (aim_open (s.full _ _ ⟨hi,ij⟩ ⟨hi,ij⟩)))
    ⟨hi,ij⟩ quota _ tail
  refine ⟨_,hv,(noLine.pair i j).sub ?_⟩
  intro x hx
  by_cases xi : x=i
  · exact .inl xi
  by_cases xj : x=j
  · exact .inr xj
  rw [add_other xi,inc_other xj] at hx
  obtain ⟨one,zero⟩ := cap x xi
  have inU : U x := by
    have he : linked (clip w j D) (outer a b j) b j x :=
      Classical.byContradiction (fun false' => by have := zero false';grind)
    have hb := he.2.1.1
    unfold w turnNet both erase wheel others at hb
    grind
  grind

theorem from_b (h : ∀ i, U i → others a b i) (ab : a≠b)
    (quota : 1≤m) (bound : m≤5) (many : m ≤ size U) (time : n ≤ m+1 + size U) :
    Secure n (wheel a b U) (some b) (Mid a b U) := by
  obtain ⟨q,hq,large⟩ :
      ∃ q, others a b q ∧ m+1 ≤ size (fun i => U i ∨ i=q) := by
    by_cases seven : m+1 ≤ size U
    · obtain ⟨q,uq⟩ := pick (S:=U) (by omega)
      exact ⟨q,h q uq,Nat.le_trans seven (size_mono fun i hi => .inl hi)⟩
    obtain ⟨q,hq,nu⟩ := pick (S:=fun q => others a b q ∧ ¬U q) (by
      have t := partition (others a b) U
      rw [num_others ab] at t
      have lt := size_mono (S:=fun i => others a b i ∧ U i) (T:=U) (fun i hi => hi.2)
      omega)
    exact ⟨q,hq,by rw [insert_eq nu];omega⟩
  let T : Sites := fun i => U i ∨ i=q
  have sub : ∀ i, T i → others a b i := by unfold T;grind
  have rb : wheel a b U b = U := by
    have nb : ¬U b := fun x => (h _ x).2 rfl
    funext x
    simp [wheel,others,nb]
  have nz : ¬T b := fun y => (sub _ y).2 rfl
  have gap : ¬wheel a b U b b := by
    rw [rb]
    exact fun ub => nz (.inl ub)
  have pos : 0 < size (wheel a b U b) := by rw [rb];omega
  have r : n-size (wheel a b U b) ≤ size T := by rw [rb];exact Nat.le_trans (by omega) large
  have s : strip (wheel a b U) b = clique (others a b) := by
    apply grid_eq
    unfold strip wheel clique others
    grind
  have amp : Ample (n-size (wheel a b U b)) (clique (others a b)) T (fun _ => False) := by
    refine ⟨r,?_,?_⟩
    · intro p hp
      have z := sub _ hp
      obtain ⟨i,hi,ne⟩ := pick (S:=without (others a b) p) (by
        have d := drop_eq z
        rw [num_others ab] at d
        unfold without;omega)
      exact ⟨⟨z,z⟩,i,ne,z,hi⟩
    intro i
    by_cases ok : others a b i
    · exact .inl (Nat.le_trans r (size_mono fun j hj => ⟨⟨ok,sub _ hj⟩,hj⟩))
    exact .inr fun j x => (ok x.1).elim
  have full : ∀ j, wheel a b U b j → Ample (n-size (wheel a b U b))
      (edge (strip (wheel a b U) b) j b) T (fun _ => False) := by
    intro j hj
    rw [rb] at hj
    rw [s]
    exact amp.edge (Nat.le_trans r (size_mono fun k hk => ⟨⟨h _ hj,sub _ hk⟩,hk⟩))
  have sym : ∀ i, wheel a b U b i ↔ wheel a b U i b := by unfold wheel;grind
  apply (intercept gap sym pos nz full).mono
  intro v cap
  apply noLine.sub (noLine.pair b q)
  intro i hi
  by_cases ib : i=b
  · exact .inl ib
  obtain ⟨one,zero⟩ := cap i ib
  unfold T at zero
  unfold pair
  by_cases ui : U i <;> grind

theorem start_b (h : ∀ i, U i → others a b i) (ab : a≠b)
    (quota : 1≤m) (bound : m≤5) (many : m ≤ size U) (time : n+1 ≤ m+1 + size U) (slot : wheel a b U b j) :
    Defend n (erase (wheel a b U) b j) (aim (erase (wheel a b U) b j) j)
      (fun v => Mid a b U (add b v)) := by
  intro B reply
  let C : Goal := fun v => ∃ w, B w ∧ v = add b w
  have play : Race (n+1) (wheel a b U) (some b) C := by
    rw [Race]
    right
    refine ⟨b,j,by simp,slot,fun d => ⟨_,reply.1 d,rfl⟩,?_⟩
    intro i k ok e
    exact (reply.2 i k ok e).mono fun v hv => ⟨v,hv,rfl⟩
  obtain ⟨v,⟨w,hw,rfl⟩,cap⟩ := from_b h ab quota bound many time _ play
  exact ⟨w,hw,cap⟩

#print axioms across
#print axioms start_b

theorem Reserve.free (h : Reserve u b U) :
    (b,4) ∈ u.moves ∧ grid (u.play false (b,4)) = wheel 4 b U ∧
    (u.play false (b,4)).active = none ∧ ¬(u.play false (b,4)).won true = true ∧
    Force (2*(5+size U)+1) true (u.play false (b,4)) := by
  have ba : grid u b 4 := by rw [h.slots];exact .inr ⟨rfl,rfl⟩
  have act : allows u.active b := .inr (h.act.trans (aim_open ba))
  have leg := (move_iff _ _ _).mpr ⟨act,ba⟩
  have nu : ¬U 4 := fun t => (h.sub _ t).1 rfl
  have net : grid (u.play false (b,4)) = wheel 4 b U := by
    rw [grid_play leg,h.slots]
    exact remove_edge (by simp [wheel,others,nu,h.ne])
  refine ⟨leg,net,?_,no_x_win ?_,force_send (h.high.weaken (by omega)) (no_x_win h.basic) act ba⟩
  · rw [next_active,net]
    exact aim_empty (by simp [emptyRow,wheel,others,h.ne,nu])
  intro i
  exact Nat.le_trans (h.basic i) (by simpa using cost_step leg false i)

theorem Reserve.optionsAt (h : Reserve u b U) (quota : 1≤m) (bound : m≤5) (many : m ≤ size U)
    (move : Best (u.play false (b,4)) (2*(m+size U)) (i,j)) :
    others 4 b i ∧ (j=i ∨ j=b ∧ U i) := by
  obtain ⟨leg,net,_,_,_⟩ := h.free
  have slot := ((move_iff _ _ _).mp move.1).2
  rw [net] at slot
  have reply := chosen (n:=m+size U) move.1 move.2
  rw [net] at reply
  have nope (stop : Defend (m+size U) (erase (wheel 4 b U) i j)
      (aim (erase (wheel 4 b U) i j) j) (fun v => Mid 4 b U (add i v))) : False := by
    obtain ⟨v,hv,cap⟩ := stop _ reply
    have bound := size_mono h.sub
    rw [num_others h.ne] at bound
    exact h.refute (budget_back leg hv) (by omega) cap
  rcases slot with ⟨oi,oj⟩|⟨eq,uj⟩|⟨eq,ui⟩
  · by_cases ij : i=j
    · exact ⟨oi,.inl ij.symm⟩
    exact (nope (across h.sub h.ne oi oj ij (by omega))).elim
  · subst i
    exact (nope (start_b h.sub h.ne quota bound many (by omega) (.inr (.inl ⟨rfl,uj⟩)))).elim
  exact ⟨h.sub _ ui,.inr ⟨eq,ui⟩⟩

theorem Reserve.options (h : Reserve u b U) (many : 5 ≤ size U)
    (move : Best (u.play false (b,4)) (2*(5+size U)) (i,j)) :
    others 4 b i ∧ (j=i ∨ j=b ∧ U i) := by
  exact h.optionsAt (by decide : 1≤5) (Nat.le_refl _) many move

#print axioms Reserve.options

end Late
end
end UT3.Kernel
