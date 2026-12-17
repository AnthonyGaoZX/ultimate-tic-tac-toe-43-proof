import UT3.Kernel.Seven

/-! The common six-field position with two possible additional neighbours. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical


structure Core (e : Grid) (W : Sites) (b c : Sq) : Prop where
  ne : b≠c
  nb : ¬W b
  nc : ¬W c
  six : size W = 6
  sym : Sym e
  cover : ∀ i j, e i j → W i ∨ i=b ∨ i=c
  full : ∀ i j, W i → W j → e i j

def degree (e : Grid) (b c p : Sq) := 5 + bit (e b p) + bit (e c p)
def rest (W M : Sites) (p : Sq) : Sites := fun i => without W p i ∧ ¬M i
def remove (e : Grid) (p : Sq) := strip (erase e p p) p
def costed (e : Grid) (W : Sites) (b c : Sq) :=
  supply e W b + supply e W c + bit (e b c)

variable {e : Grid} {W : Sites} {b c p : Sq}

theorem Core.limit (h : Core e W b c) (q : Sq) : supply e W q ≤ 6 :=
  h.six ▸ size_mono (S:=fun i => e q i ∧ W i) (T:=W) fun _ hi => hi.2

theorem Core.row (h : Core e W b c) (hp : W p) :
    size ((erase e p p) p) = degree e b c p := by
  have npb : p≠b := by have := h.nb; grind
  have npc : p≠c := by have := h.nc; grind
  have nbc := h.ne
  have f := size_decomp ((erase e p p) p) c
  have g := size_decomp (fun j => erase e p p p j ∧ j≠c) b
  have eq : size (fun j => (erase e p p p j ∧ j≠c) ∧ j≠b) + 1 = size W := by
    have eq1 : size (fun j => (erase e p p p j ∧ j≠c) ∧ j≠b) =
        size (fun j => W j ∧ j≠p) := by
      apply size_eq
      intro j
      have := h.cover j p
      have := h.sym p j
      have := h.full p j
      have := h.nb
      have := h.nc
      unfold erase
      grind
    rw [eq1,drop_eq hp]
  have rb : (erase e p p p b ∧ b≠c) = e b p := by
    apply propext
    have := h.sym p b
    unfold erase
    grind
  have rc : erase e p p p c = e c p := by
    apply propext
    have := h.sym p c
    unfold erase
    grind
  rw [rb] at g
  rw [rc] at f
  rw [h.six] at eq
  unfold degree
  omega

theorem Core.pair (h : Core e W b c) (p : Sq) :
    ∀ q, erase e p p p q ↔ erase e p p q p := by
  intro q
  have := h.sym p q
  unfold erase
  grind

theorem Core.freeze {n : Nat} (h : Core e W b c) (hp : W p)
    (time : n ≤ degree e b c p) :
    Defend n e none (Alone p) := by
  rw [← h.row hp] at time
  intro B reply
  exact locked (by simp [erase]) (h.pair p) time B
    (reply.2 p p (allows_free p) (h.full p p hp hp))

theorem Core.after {M : Sites} {n : Nat} (h : Core e W b c) (hp : W p)
    (many : n + size M ≤ 5) (hb : n + supply e M b + bit (e b p) ≤ supply e W b)
    (hc : n + supply e M c + bit (e c p) ≤ supply e W c) :
    Ample n (remove e p) (rest W M p) (fun _ => False) := by
  have five : size (without W p) = 5 := by
    have s := drop_eq hp
    rw [h.six] at s
    unfold without
    omega
  have count : n ≤ size (rest W M p) := by
    have := diff_bound (without W p) M
    unfold rest
    omega
  have complete (i j : Sq) (hi : without W p i) (hj : without W p j) :
      remove e p i j :=
    ⟨⟨h.full i j hi.1 hj.1,fun z => hi.2 z.1⟩,hi.2,hj.2⟩
  have hub (i : Sq) (ne : i≠p) (cap : n + supply e M i + bit (e i p) ≤ supply e W i) :
      n ≤ supply (remove e p) (rest W M p) i := by
    let R := fun j => e i j ∧ W j
    have u := size_decomp R p
    rw [show R p = e i p by simp [R,hp]] at u
    have v := partition (without R p) M
    have mv : size (fun j => without R p j ∧ M j) ≤ supply e M i :=
      size_mono (fun _ h => ⟨h.1.1.1,h.2⟩)
    have sub : size (fun j => without R p j ∧ ¬M j) ≤ supply (remove e p) (rest W M p) i := by
      apply size_mono
      unfold R without rest without remove strip erase
      grind
    change _ ≤ size R at cap
    unfold without at v sub mv
    omega
  constructor
  · exact count
  · intro i hi
    have d := drop_le (without W p) i
    obtain ⟨j,hj,ne⟩ := pick (S:=fun j => without W p j ∧ j≠i) (by omega)
    exact ⟨complete i i hi.1 hi.1,j,ne,complete i j hi.1 hj⟩
  · intro i
    by_cases empty : emptyRow (remove e p) i
    · exact .inr fun j hh => (empty j hh).elim
    obtain ⟨j,hj⟩ : ∃ j, remove e p i j :=
      Classical.byContradiction fun nope => empty fun j ok => nope ⟨j,ok⟩
    left
    rcases h.cover i j hj.1.1 with hi|rfl|rfl
    · exact Nat.le_trans count (size_mono fun j ht =>
        ⟨complete _ _ ⟨hi,hj.2.1⟩ ht.1,ht⟩)
    · exact hub _ hj.2.1 hb
    · exact hub _ hj.2.1 hc

def Trim (W M : Sites) (p : Sq) (v : Profile) :=
  ∃ x, ∀ j, j≠p → v j ≤ 1 ∧ (j≠x → ¬rest W M p j → v j=0)

theorem Core.trim {M : Sites} {n : Nat} (h : Core e W b c) (hp : W p)
    (space : n - degree e b c p ≤ 1 ∨
      ((n - degree e b c p) + size M ≤ 5 ∧
       (n - degree e b c p) + supply e M b + bit (e b p) ≤ supply e W b ∧
       (n - degree e b c p) + supply e M c + bit (e c p) ≤ supply e W c)) :
    Defend n e none (Trim W M p) := by
  intro B reply
  have X := reply.2 p p (allows_free p) (h.full p p hp hp)
  rcases lock (by simp [erase]) (h.pair p) X with ⟨v,hv,alone⟩|⟨_,play⟩
  · refine ⟨v,hv,p,?_⟩
    intro j ne
    simp [alone j ne]
  rw [h.row hp] at play
  rcases space with tiny|⟨many,hb,hc⟩
  · obtain ⟨v,hv,x,cp⟩ := short tiny _ play
    refine ⟨inc p (degree e b c p) v,hv,x,?_⟩
    intro j ne
    rw [inc_other ne]
    exact ⟨(cp j).1,fun nx _ => (cp j).2 nx⟩
  · obtain ⟨v,hv,x,cp⟩ := (h.after hp many hb hc).spread _ play
    refine ⟨inc p (degree e b c p) v,hv,x,?_⟩
    intro j ne
    rw [inc_other ne]
    exact cp j (by simp)

theorem Core.rowLimit (h : Core e W b c) (hp : W p) (i : Sq) :
    supply e W i ≤ 5 + bit (e i p) := by
  have count := size_decomp (fun j => e i j ∧ W j) p
  rw [show (e i p ∧ W p) = e i p by simp [hp]] at count
  have sub : size (fun j => (e i j ∧ W j) ∧ j≠p) ≤ size (without W p) :=
    size_mono (fun _ h => ⟨h.1.2,h.2⟩)
  have d := drop_eq hp
  rw [h.six] at d
  unfold without at sub
  unfold supply
  omega

theorem supply_le (e : Grid) (M : Sites) (i : Sq) : supply e M i ≤ size M :=
  size_mono (fun _ h => h.2)

/-- Immediately after the first diversion, O is free. There is no b-c
edge left. All the other fields require at least two new visits. -/
theorem Core.pivot {S : Sites} {n : Nat} (h : Core e W b c)
    (no : ¬ e b c) (lower : n+1 ≤ costed e W b c)
    {a : Sq} (sub : ∀ i, S i → trio a b c i) (ok : noLine S) :
    Defend n e none (fun v => noLine (fun i => S i ∨ 2 ≤ v i)) := by
  obtain ⟨p,hp,safe⟩ := extend_trio (T:=W) (by rw [h.six]; decide) sub ok
  have cond :
      n - degree e b c p ≤ 1 ∨
      ((n - degree e b c p) + size (fun _ => False) ≤ 5 ∧
       (n - degree e b c p) + supply e (fun _ => False) b + bit (e b p) ≤ supply e W b ∧
       (n - degree e b c p) + supply e (fun _ => False) c + bit (e c p) ≤ supply e W c) := by
    have := h.rowLimit hp b
    have := h.rowLimit hp c
    have := supply_le e (fun _ => False) b
    have := supply_le e (fun _ => False) c
    unfold costed at lower
    rw [bit_false no] at lower
    unfold degree
    have := size_none
    omega
  intro B reply
  obtain ⟨v,hv,x,cap⟩ := h.trim hp cond _ reply
  refine ⟨v,hv,safe.sub ?_⟩
  intro i hi
  rcases hi with good|twice
  · exact Or.inl good
  · exact Or.inr (Classical.byContradiction fun ne => by
      have := (cap i ne).1
      omega)

def linked (e : Grid) (W : Sites) (b c : Sq) : Sites :=
  fun i => W i ∧ e b i ∧ e c i
def attached (e : Grid) (W : Sites) (b c : Sq) : Sites :=
  fun i => W i ∧ (e b i ∨ e c i)

theorem Core.count (_h : Core e W b c) :
    supply e W b + supply e W c =
      size (linked e W b c) + size (attached e W b c) := by
  unfold supply linked attached
  apply eq_on_sum
  intro i
  by_cases a : W i <;> by_cases d : e b i <;> by_cases f : e c i <;> simp [a,d,f]

theorem Core.at_most (h : Core e W b c) :
    size (linked e W b c) ≤ size (attached e W b c) ∧ size (attached e W b c) ≤ 6 :=
  ⟨size_mono fun _ w => ⟨w.1,.inl w.2.1⟩,
   Nat.le_trans (size_mono (T:=W) fun _ w => w.1) (Nat.le_of_eq h.six)⟩

end
end UT3.Kernel
