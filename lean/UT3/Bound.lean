import UT3.Cost

namespace UT3

def quota (n : Nat) (x : Bool) := (n + (if x then 1 else 0)) / 2

def charge (b : Board) (i : Sq) := cost (b.atF i)

def optimistic (b : Board) (f : Sq) (i : Sq) :=
  if i = f then charge b i - 1 else charge b i

def feasible (b : Board) (x : Bool) (n : Nat) : Bool :=
  match x, b.active with
  | true, some f => lines.any fun l => decide (triple (optimistic b f) l ≤ quota n x - 1)
  | _, _ => lines.any fun l => decide (triple (charge b) l ≤ quota n x)

theorem legal_parts {b : Board} {m : Move} (h : m ∈ b.moves) :
    m.1 ∈ b.fields ∧ m.2 ∈ vacant (b.atF m.1) := by
  rcases List.mem_flatMap.mp h with ⟨i,hi,hm⟩
  rcases List.mem_map.mp hm with ⟨j,hj,rfl⟩
  exact ⟨hi,hj⟩

theorem cost_step {b : Board} {m : Move} (h : m ∈ b.moves) (x : Bool) (i : Sq) :
    charge b i ≤ charge (b.play x m) i + (if i = m.1 ∧ x then 1 else 0) := by
  by_cases e : i = m.1
  · subst i
    simpa [charge, Board.atF, Board.play] using cost_mark (b.atF m.1) x m.2 (legal_parts h).2
  · have ne : m.1.val ≠ i.val := fun k => e (Fin.ext k.symm)
    simp [charge, Board.play, Board.atF, Vector.getElem_set_ne, ne, e]

theorem cost_line {b : Board} {m : Move} (h : m ∈ b.moves) (x : Bool)
    (l : Line) (hl : l ∈ lines) :
    triple (charge b) l ≤ triple (charge (b.play x m)) l + (if x then 1 else 0) := by
  have h1 := cost_step h x l.1
  have h2 := cost_step h x l.2.1
  have h3 := cost_step h x l.2.2
  have u := one_cell l hl m.1
  unfold triple
  cases x <;> simp only [Bool.false_eq_true, and_false, and_true, ↓reduceIte] at * <;> omega

theorem won_cost {b : Board} (h : b.won true = true) :
    ∃ l ∈ lines, triple (charge b) l = 0 := by
  obtain ⟨⟨a,b',c⟩,hl,ht⟩ := List.any_eq_true.mp h
  simp [color] at ht
  exact ⟨(a,b',c), hl, by
    simp [triple, charge, owner_zero ht.1.1,owner_zero ht.1.2,owner_zero ht.2]⟩

theorem Force.afford {n : Nat} {x : Bool} {b : Board} (h : Force n x b) :
    ∃ l ∈ lines, triple (charge b) l ≤ quota n x := by
  induction n generalizing b x with
  | zero =>
    obtain ⟨l,hl,e⟩ := won_cost h
    exact ⟨l,hl,by omega⟩
  | succ n ih =>
    rw [Force] at h
    rcases h with h | ⟨_,nonempty,h⟩
    · obtain ⟨l,hl,e⟩ := won_cost h
      exact ⟨l,hl,by omega⟩
    have move : ∃ m ∈ b.moves, Force n (!x) (b.play x m) := by
      cases x
      · obtain ⟨m,hm⟩ := List.exists_mem_of_ne_nil _ nonempty
        exact ⟨m,hm,h m hm⟩
      · exact h
    obtain ⟨m,hm,hw⟩ := move
    obtain ⟨l,hl,hb⟩ := ih hw
    have hc := cost_line hm x l hl
    refine ⟨l,hl,?_⟩
    cases x <;> simp only [quota,Bool.false_eq_true,Bool.not_true,Bool.not_false,↓reduceIte] at hc hb ⊢ <;> omega

theorem Force.feasible {n : Nat} {x : Bool} {b : Board} (h : Force (n+1) x b) :
    UT3.feasible b x (n+1) = true := by
  have raw := h.afford
  unfold UT3.feasible
  split
  · rename_i _ f act
    rw [Force] at h
    apply List.any_eq_true.mpr
    rcases h with h | ⟨_,_,h⟩
    · obtain ⟨l,hl,e⟩ := won_cost h
      refine ⟨l,hl,decide_eq_true ?_⟩
      unfold triple at *
      simp only [optimistic]
      split <;> split <;> split <;> omega
    obtain ⟨m,hm,hw⟩ := h
    have eq := (legal_parts hm).1
    simp [Board.fields,act] at eq
    subst f
    obtain ⟨l,hl,hb⟩ := hw.afford
    have dec (i : Sq) : optimistic b m.1 i ≤ charge (b.play true m) i := by
      have hh := cost_step hm true i
      by_cases hi : i = m.1 <;> simp [optimistic,hi] at hh ⊢ <;> omega
    refine ⟨l,hl,decide_eq_true ?_⟩
    have d1 := dec l.1
    have d2 := dec l.2.1
    have d3 := dec l.2.2
    simp only [triple, quota, Bool.false_eq_true, ↓reduceIte] at hb ⊢
    omega
  · obtain ⟨l,hl,hb⟩ := raw
    exact List.any_eq_true.mpr ⟨l,hl,decide_eq_true hb⟩

end UT3
