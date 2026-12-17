import UT3.Kernel.Shift

/-! On the last exit from a locked row O can start the next distribution immediately. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

variable {a b c i j k p q : Sq} {m n : Nat} {T I W M S : Sites} {v : Profile}
    {e w : Grid} {g : Option Sq} {B : Goal}


def StrictTrim (p : Sq) (T : Sites) (v : Profile) : Prop :=
  ∀ i, i≠p → v i ≤ 1 ∧ (¬T i → v i = 0)

theorem StrictTrim.mono (cap : StrictTrim p T v) (sub : ∀ i, T i → S i) :
    StrictTrim p S v :=
  fun i ne => ⟨(cap i ne).1,fun h => (cap i ne).2 (fun t => h (sub i t))⟩

theorem StrictTrim.add (cap : StrictTrim p T v) : StrictTrim p T (UT3.Kernel.add p v) := by
  intro i ne
  rw [add_other ne]
  exact cap i ne

theorem StrictTrim.only (cap : Alone p v) : StrictTrim p T v := by
  intro i ne
  simp [cap i ne]

theorem Ample.direct (h : Ample n e T (fun _ => False)) (np : ¬T p)
    (empty : emptyRow e p) (play : Replies n e (aim e q) B) :
    ∃ v, B v ∧ StrictTrim p T v := by
  cases n with
  | zero => exact ⟨nilV,play.1 rfl,by simp [StrictTrim,nilV]⟩
  | succ n =>
    have gone : erase e p q = e := by
      apply grid_eq
      intro i j
      have := empty j
      unfold erase
      grind
    have reply : Replies (n+1) (erase e p q) (aim (erase e p q) q) B := by rwa [gone]
    obtain ⟨i,w,inT,hw,restart⟩ := h.send np reply
    have ti := inT.resolve_right id
    obtain ⟨v,hv,cap⟩ := hw.go (i:=i) (by simp [without]) _ restart
    refine ⟨v,hv,fun j _ => ⟨(cap j (by simp)).1,?_⟩⟩
    intro nt
    exact (cap j (by simp)).2 (by grind) (fun u => nt u.1)

theorem Ample.edge (h : Ample n e T (fun _ => False)) (hq : n ≤ supply e T q) :
    Ample n (UT3.Kernel.edge e q p) T (fun _ => False) := by
  refine ⟨h.many,?_,?_⟩
  · intro i hi
    obtain ⟨o,j,ne,y⟩ := h.fresh i hi
    exact ⟨Or.inl o,j,ne,Or.inl y⟩
  intro i
  have more : supply e T i ≤ supply (UT3.Kernel.edge e q p) T i :=
    size_mono fun _ hi => ⟨.inl hi.1,hi.2⟩
  rcases h.rows i with ok|miss
  · exact .inl (Nat.le_trans ok more)
  by_cases iq : i=q
  · subst i; exact .inl (Nat.le_trans hq more)
  right
  intro j hj
  exact (miss j (hj.resolve_right fun z => iq z.1)).1.elim

theorem intercept (spent : ¬ e p p) (mirror : ∀ q, e p q ↔ e q p)
    (pos : 0 < size (e p)) (np : ¬ T p)
    (cap : ∀ q, e p q → Ample (n - size (e p)) (edge (strip e p) q p) T (fun _ => False)) :
    Secure n e (some p) (StrictTrim p T) := by
  induction n generalizing e with
  | zero => exact fun _ win => ⟨nilV,win,by simp [StrictTrim,nilV]⟩
  | succ n ih =>
    intro B play
    rcases play.at with stop|⟨q,hq,O⟩
    · exact ⟨nilV,stop,by simp [StrictTrim,nilV]⟩
    have pq : p≠q := by grind
    have qp := (mirror _).mp hq
    by_cases last : size (e p) ≤ 1
    · have only (z) : e p z → z=q := fun ok => small_iff.mp last z q ok hq
      have eq : erase e p q = edge (strip e p) q p := by
        apply grid_eq
        intro i j
        have r := only i
        have s := only j
        have t := mirror i
        unfold erase edge strip
        grind
      have empty : emptyRow (edge (strip e p) q p) p := by
        unfold emptyRow edge strip
        grind
      have limit := cap q hq
      rw [show n+1-size (e p)=n by omega] at limit
      rw [eq] at O
      obtain ⟨v,hv,ok⟩ := limit.direct np empty O
      exact ⟨add p v,hv,ok.add⟩
    let w := both e p q
    have cost : size (w p)+1 = size (e p) := by
      have eq : size (w p) = size (fun i => e p i ∧ i≠q) := by
        apply size_eq
        unfold w both erase
        grind
      rw [eq,drop_eq hq]
    have same : strip w p = strip e p := by
      apply grid_eq
      unfold strip w both erase
      grind
    have posw : 0 < size (w p) := by omega
    have ok : ¬w p p := fun h => spent h.1.1
    have flip (r) : w p r ↔ w r p := by
      have := mirror r
      unfold w both erase
      grind
    have ready (r) (hr : w p r) :
        Ample (n - size (w p)) (edge (strip w p) r p) T (fun _ => False) := by
      rw [same,show n-size (w p)=n+1-size (e p) by omega]
      exact cap r hr.1.1
    obtain ⟨i,hi⟩ := pick posw
    have again : Race n w (some p) (shift B p) := O.next ⟨qp,by grind⟩ ⟨i,hi⟩
    obtain ⟨v,hv,ok2⟩ := ih ok flip posw ready _ again
    exact ⟨add p v,hv,ok2.add⟩

theorem Core.direct_supply (h : Core e W b c) (hp : W p)
    (hb : n + supply e M b + bit (e b p) ≤ supply e W b)
    (hc : n + supply e M c + bit (e c p) ≤ supply e W c)
    (many : n + size M ≤ 5)
    (spot : erase e p p p q) :
    n ≤ supply (remove e p) (rest W M p) q := by
  have hub (i : Sq) (ip : i≠p) (cap : n + supply e M i + bit (e i p) ≤ supply e W i) :
      n ≤ supply (remove e p) (rest W M p) i := by
    let R := fun j => e i j ∧ W j
    have u := size_decomp R p
    rw [show R p = e i p by simp [R,hp]] at u
    have t := partition (without R p) M
    have loss : size (fun j => without R p j ∧ M j) ≤ supply e M i :=
      size_mono (fun _ z => ⟨z.1.1.1,z.2⟩)
    have rest' : size (fun j => without R p j ∧ ¬M j) ≤ supply (remove e p) (rest W M p) i := by
      apply size_mono
      unfold R without rest without remove strip erase
      grind
    change _ ≤ size R at cap
    unfold without at t loss rest'
    omega
  have qp : q≠p := fun d => spot.2 ⟨rfl,d⟩
  rcases h.cover q p ((h.sym _ _).mp spot.1) with ok|rfl|rfl
  · have total := (h.after hp many hb hc).many
    apply Nat.le_trans total
    apply size_mono
    intro i hi
    exact ⟨⟨⟨h.full q i ok hi.1.1,fun z => qp z.1⟩,qp,hi.1.2⟩,hi⟩
  · exact hub _ qp hb
  · exact hub _ qp hc

/-- Take p for X, but prevent even a single X visit outside p and the target
set. No free choice is conceded when the last edge leaves p. -/
theorem Core.redirect (h : Core e W b c) (hp : W p)
    (limit : n - degree e b c p + size M ≤ 5)
    (hb : n - degree e b c p + supply e M b + bit (e b p) ≤ supply e W b)
    (hc : n - degree e b c p + supply e M c + bit (e c p) ≤ supply e W c) :
    Defend n e none (StrictTrim p (rest W M p)) := by
  intro B reply
  have count := h.row hp
  have pos : 0 < size ((erase e p p) p) := by rw [count];unfold degree;omega
  obtain ⟨j,hj⟩ := pick pos
  have play := reply.send (allows_free p) (h.full p p hp hp) ⟨j,hj⟩
  refine intercept (by simp [erase]) (h.pair p) pos (by simp [rest,without]) ?_ B play
  intro q hq
  rw [count]
  exact (h.after hp limit hb hc).edge (h.direct_supply hp hb hc limit hq)

theorem Core.direct_all (h : Core e W b c) (hp : W p)
    (limit : n ≤ supply e W b + supply e W c) :
    Defend n e none (StrictTrim p (without W p)) := by
  let M : Sites := fun _ => False
  have hm : size M = 0 := size_none
  have cap := h.rowLimit hp b
  have cap' := h.rowLimit hp c
  have z := supply_le e M b
  have z' := supply_le e M c
  have x := bit_le (e b p)
  have y := bit_le (e c p)
  have bmin : bit (e b p) ≤ supply e W b := by
    have t := size_decomp (fun i => e b i ∧ W i) p
    rw [show (e b p ∧ W p) = e b p by simp [hp]] at t
    unfold supply
    omega
  have cmin : bit (e c p) ≤ supply e W c := by
    have t := size_decomp (fun i => e c i ∧ W i) p
    rw [show (e c p ∧ W p) = e c p by simp [hp]] at t
    unfold supply
    omega
  have ok := h.redirect (n:=n) (M:=M) hp (by unfold degree;omega)
    (by unfold degree;omega) (by unfold degree;omega)
  have eq : rest W M p = without W p := by funext i; simp [rest,M]
  rwa [eq] at ok

#print axioms Core.redirect
#print axioms Core.direct_all

end
end UT3.Kernel
