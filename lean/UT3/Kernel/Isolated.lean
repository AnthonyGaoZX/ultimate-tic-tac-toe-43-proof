import UT3.Kernel.Charges

/-! One ordinary label may have made a charged visit. It has no links to the two sending fields. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Far
open Attack

variable {a b c d i j k p q : Sq} {x : Bool} {n : Nat} {U W M : Sites} {v : Profile}
    {e : Grid} {g : Option Sq} {u : Plain}


def lone (a b c k : Sq) : Sites := fun i => outer a b c i ∧ i=k
def Broken (e : Grid) (b c k : Sq) : Prop :=
  ¬ e b k ∧ (k≠c → ¬e c k)
def total (k c b : Sq) (j d : Nat) := inc b d (inc c j (add k nilV))

variable {L r t h : Nat}

theorem lone_one : size (lone a b c k) ≤ 1 :=
  small_iff.mpr (by unfold lone; grind)

theorem no_more (a k c b : Sq) (j d : Nat) :
    ¬Threat a (total k c b j d) nilV := by
  apply safe2 b c
  intro i ib ic
  simp [total,inc,ib,ic,add,nilV]
  split <;> decide

theorem rich (s : Arena e a b c) (ki : others a b k) (br : Broken e b c k) :
    size (attached e (outer a b c) b c) + bit (e b c) ≤ 6 := by
  have le := s.at_most.2
  by_cases m : e b c
  · have kc : k≠c := fun z => br.1 (z.symm ▸ m)
    have absent : ¬attached e (outer a b c) b c k :=
      fun z => z.2.elim br.1 (br.2 kc)
    have num := insert_eq absent
    have sub : size (fun i => attached e (outer a b c) b c i ∨ i=k) ≤ size (outer a b c) := by
      apply size_mono
      rintro i (h|rfl)
      · exact h.1
      exact ⟨ki,kc⟩
    rw [num,s.six] at sub
    rw [bit_true m]
    exact sub
  rw [bit_false m]
  exact le

theorem isolate (s : Arena e a b c) (ki : others a b k) (br : Broken e b c k)
    (cnt : outlay e a b c + L = 12) (rem : n + L ≤ 11) (cost : t+h ≤ L) :
    Defend n e none (Last (outer a b c) (lone a b c k) b c (2≤h) (2≤t)) := by
  have both := s.toCore.count
  have bonus := rich s ki br
  have bc := bit_le (e b c)
  have left := s.toCore.limit b
  have right := s.toCore.limit c
  unfold outlay costed at cnt
  by_cases small : L ≤ 3
  · have ready : Ready (outer a b c) (lone a b c k) (2≤h) (2≤t) 2 := by
      exact ⟨fun _ y => y.1,Nat.le_trans lone_one (by decide),
        fun _ => by omega,fun _ _ => lone_one⟩
    have count : 3 ≤ size (linked e (outer a b c) b c) := by omega
    have lt := Nat.lt_of_le_of_lt (ready.exclude (by decide) b c)
      (Nat.lt_of_lt_of_le (by decide : 2 < 3) count)
    obtain ⟨p,⟨hp,pb,pc⟩,safe⟩ := choose_outside lt
    have eq : degree e b c p = 7 := by simp [degree,pb,pc]
    have l : supply e (lone a b c k) b = 0 := by
      apply size_zero
      rintro i ⟨ed,_,rfl⟩
      exact br.1 ed
    have r : supply e (lone a b c k) c = 0 := by
      apply size_zero
      rintro i ⟨ed,hi,rfl⟩
      exact br.2 hi.2 ed
    intro P play
    have m := lone_one (a:=a) (b:=b) (c:=c) (k:=k)
    obtain ⟨v,hv,cap⟩ := s.toCore.trim (M:=lone a b c k) (n:=n) hp
      (by rw [eq,l,r,bit_true pb,bit_true pc]; omega) _ play
    exact ⟨v,hv,ready.safe (by decide) s.nb s.nc safe cap⟩
  have := s.at_most.1
  exact s.toCore.heavy (by omega) (by intro; omega) (by intro; omega)

theorem isolated (s : Arena e a b c) (ki : others a b k) (br : Broken e b c k)
    (z : k=c → t=0) (cnt : outlay e a b c + L = 12) (rem : n+L ≤ 11) (cost : t+h ≤ L)
    (H : Pursuit a b false n e none (total k c b t h)) : False := by
  obtain ⟨w,⟨l,hl,win⟩,stop⟩ :=
    isolate s ki br cnt rem cost _ (H.replies (no_more _ _ _ _ _ _))
  apply stop l hl
  intro i hi
  obtain ⟨ia,hit⟩ := win i hi
  have bc := s.ne
  have kb := ki.2
  by_cases ib : i=b
  · subst i
    simp [total,inc,bc,Ne.symm kb,add,nilV] at hit
    exact .inl ⟨rfl,by omega⟩
  by_cases ic : i=c
  · subst i
    right; left
    refine ⟨rfl,?_⟩
    by_cases kc : k=c
    · have := z kc
      simp [total,inc,ib,kc,add,nilV] at hit
      omega
    simp [total,inc,ib,Ne.symm kc,add,nilV] at hit
    omega
  have wi : outer a b c i := ⟨⟨ia,ib⟩,ic⟩
  refine .inr (.inr ⟨wi,?_⟩)
  by_cases ik : i=k
  · subst i
    simp [total,inc,ib,ic,add,nilV] at hit
    exact .inr ⟨⟨wi,rfl⟩,by omega⟩
  left
  simpa [total,inc,ib,ic,add,nilV,ik] using hit

def singleton (q : Sq) : Sites := fun i => i=q
theorem one (q : Sq) : size (singleton q)=1 := bit_unit q

theorem takeB (s : Arena e a b c) (ki : others a b k) (br : Broken e b c k)
    (z : k=c → t=0) (cnt : outlay e a b c + (r+t+h) = 12) (rem : n+(r+t+h)=12)
    (H : Pursuit a b true n (edge e b a) (some b) (total k c b t h)) : False := by
  induction n generalizing e h with
  | zero => exact no_more _ _ _ _ _ _ H.done
  | succ n ih =>
    have no := no_more a k c b t h
    obtain ⟨q,hq,next⟩ := H.at no
    have gone : ¬ e b a := fun v => s.dead b ((s.sym _ _).mp v)
    by_cases qa : q=a
    · subst q
      have O := next.free (.inl rfl)
      rw [remove_edge gone,aim_empty s.dead] at O
      exact isolated s ki br z cnt (by omega) (by omega) O
    have leg : e b q := hq.resolve_right (by grind)
    have qb : q≠b := fun eq => s.bb (eq ▸ leg)
    have back : erase (edge e b a) b q q b :=
      ⟨.inl ((s.sym _ _).mp leg),by grind⟩
    have room : erase (erase (edge e b a) b q) q b b a :=
      ⟨⟨.inr ⟨rfl,rfl⟩,by grind⟩,by grind⟩
    have eq : add b (total k c b t h) = total k c b t (h+1) := by
      funext i
      by_cases ib : i=b <;> simp [total,add,inc,ib,Nat.add_assoc]
    have O := next.pay
    rw [eq] at O
    have step := O.send (no_more _ _ _ _ _ _) back ⟨a,room⟩
    have grid : erase (erase (edge e b a) b q) q b =
        edge (clip e b (singleton q)) b a := by
      apply grid_eq
      unfold erase clip edge singleton
      grind
    rw [grid] at step
    have drop := s.countLeft (D:=singleton q) (fun i he => (show i=q from he).symm ▸ leg)
    rw [one] at drop
    have br' : Broken (clip e b (singleton q)) b c k :=
      ⟨fun m => br.1 m.1,fun ne m => br.2 ne m.1⟩
    exact ih (s.clipLeft _) br' (by omega) (by omega) step

theorem payC (k c b : Sq) (t : Nat) :
    add c (total k c b t 0) = total k c b (t+1) 0 := by
  funext i
  by_cases ic : i=c <;> simp [total,add,inc,ic,Nat.add_assoc]

theorem takeC (s : Arena e a b c) (ki : others a b k) (br : Broken e b c k)
    (kc : k≠c) (cnt : outlay e a b c + (r+t) = 11) (rem : n+(r+t)=12)
    (H : Pursuit a b true n (corridor e a b k c) (some c) (total k c b t 0)) : False := by
  induction n generalizing e t with
  | zero => exact no_more _ _ _ _ _ _ H.done
  | succ n ih =>
    have ka := ki.1
    have kb := ki.2
    have bc := s.ne
    have cc := s.cc
    have ac := s.diff.2.1
    have gone : ¬e k b := fun v => br.1 ((s.sym _ _).mpr v)
    have miss := br.2 kc
    obtain ⟨q,hq,next⟩ := H.at (no_more _ _ _ _ _ _)
    have O := next.pay
    rw [payC] at O
    by_cases qk : q=k
    · subst q
      have back : erase (corridor e a b k c) c k k b := by unfold erase corridor edge; grind
      have room : erase (erase (corridor e a b k c) c k) k b b a := by
        unfold erase corridor edge
        grind
      have step := O.send (no_more _ _ _ _ _ _) back ⟨a,room⟩
      have grid : erase (erase (corridor e a b k c) c k) k b = edge e b a := by
        apply grid_eq
        unfold erase corridor edge
        grind
      rw [grid] at step
      exact takeB (r:=r) s ki br (by grind) (by omega) (by omega) step
    have leg : e c q := by unfold corridor edge at hq; grind
    have qc : q≠c := by grind
    have back : erase (corridor e a b k c) c q q c :=
      ⟨.inl (.inl (.inl ((s.sym _ _).mp leg))),by grind⟩
    have room : erase (erase (corridor e a b k c) c q) q c c k := by
      unfold erase corridor edge
      grind
    have step := O.send (no_more _ _ _ _ _ _) back ⟨k,room⟩
    have grid : erase (erase (corridor e a b k c) c q) q c =
        corridor (clip e c (singleton q)) a b k c := by
      apply grid_eq
      unfold erase corridor edge clip singleton
      grind
    rw [grid] at step
    have drop := s.countRight (D:=singleton q) (fun i he => (show i=q from he).symm ▸ leg)
    rw [one] at drop
    have br' : Broken (clip e c (singleton q)) b c k :=
      ⟨fun m => br.1 m.1,fun ne m => br.2 ne m.1⟩
    exact ih (s.clipRight _) br' (by omega) (by omega) step

end Far
end
end UT3.Kernel
