import UT3.Kernel.Sprint

/-! Before the second special, the unvisited ordinary fields cost two each. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Shift
open Prefix Attack

variable {u : Board} {path : List Sq} {i j k f g p q c d t : Sq} {n : Nat} {A D S P : Sites}


def pairPlay (u : Board) (f k i j : Sq) : Board := (u.play false (f,k)).play true (i,j)
def at17 (path : List Sq) (c : Sq) := pairPlay (centre path) 4 c c c

structure Setup (u : Board) (c d : Sq) (A S : Sites) : Prop where
  stage : Pre (view u) c d A S
  act : Active (view u) c
  openAll : ∀ i j, i≠4 → A j → grid u i j
  basic : ∀ i, 1 ≤ charge u i
  cold : ∀ i, A i → 2 ≤ charge u i
  prepare : size S=2 → 2 ≤ charge u d

theorem setup17 (nd : path.Nodup) (nc : 4∉path) (len : path.length=7)
    (op : Opposite c d) (fresh : c∉path) :
    Setup (at17 path c) c d (ordinary c d) (pair 4 d) := by
  obtain ⟨fr,num⟩ := path_standard nd nc
  have cf := Ne.symm op.1.1
  obtain ⟨o,s,_,x⟩ := playO fr cf (show ¬used path c from fresh)
  have eq : view (at17 path c) = ply17 path c := by
    rw [at17,pairPlay,view_play (x c),view_play o]
    rfl
  have gap (i : Sq) : 1 ≤ charge (at17 path c) i ∧ (i≠c → 2 ≤ charge (at17 path c) i) := by
    have w := cost_step (x c) true i
    have q := (s.gap i).1
    unfold at17 pairPlay
    by_cases same : i=c <;> simp [same] at w q ⊢ <;> omega
  refine ⟨by rw [eq]; exact ready17 nd nc len op fresh,
    by rw [eq]; exact arrived,?_,fun i => (gap i).1,fun i hi => (gap i).2 hi.1.2,
    fun _ => (gap d).2 (Ne.symm op.1.2.2)⟩
  intro i j i4 hj
  rw [at17,pairPlay,grid_play (x c),s.layout]
  simp [erase,track,i4,hj.1.1,hj.1.2]

theorem toBoard {m : Move} (leg : m ∈ (view u).moves) : m ∈ u.moves := by
  rwa [view_moves] at leg

theorem Setup.offer (h : Setup u c d A S) (m : A k ∨ S k) :
    (c,k) ∈ u.moves := by
  have yes := (h.stage.sc _).mpr m
  exact toBoard (legal.mpr ⟨.inr (h.act.trans (aim_open yes)),yes⟩)

theorem Setup.normal (h : Setup u c d A S) (op : Opposite c d)
    (m : A k) : Setup (pairPlay u c k k c) c d (without A k) S := by
  have ok := h.stage.aw _ m
  have o := h.offer (.inl m)
  have r := h.stage.stock.room notC ok m
  rw [target,ite_eq_left ok] at r
  have x : (k,c) ∈ (u.play false (c,k)).moves := by
    apply toBoard
    rw [view_play o]
    exact legal.mpr ⟨allows_dest _ _ _,r⟩
  have eq : view (pairPlay u c k k c) = answer (view u) c k k c := by
    rw [pairPlay,view_play x,view_play o]
    rfl
  have low (i : Sq) :
      charge u i ≤ charge (pairPlay u c k k c) i + (if i=k then 1 else 0) := by
    have p := cost_step o false i
    have q := cost_step x true i
    unfold pairPlay
    simp at p q
    omega
  refine ⟨by rw [eq];exact h.stage.normal op m,by rw [eq];exact arrived,?_,?_,?_,?_⟩
  · intro i j i4 hj
    rw [pairPlay,grid_play x,grid_play o]
    have jc := (h.stage.aw _ hj.1).1.2
    exact ⟨⟨h.openAll i j i4 hj.1,fun e => hj.2 e.2⟩,fun e => jc e.2⟩
  · intro i
    have z := low i
    by_cases eq : i=k <;> simp [eq] at z
    · subst i
      have := h.cold k m
      omega
    have := h.basic i
    omega
  · intro i hi
    have := h.cold i hi.1
    have ne := hi.2
    have b := low i
    rw [ite_eq_right ne] at b
    omega
  intro two
  have := h.prepare two
  have ne := Ne.symm ok.2
  have b := low d
  rw [ite_eq_right ne] at b
  omega

theorem Setup.first (h : Setup u c d A S) (op : Opposite c d)
    (m : S k) (two : size S=2) :
    Setup (pairPlay u c k d c) c d A (without S k) := by
  have o := h.offer (.inr m)
  have dc := Ne.symm op.1.2.2
  have r : slots (putO (view u) c k) d c := by
    rw [o_slot]
    exact ⟨(h.stage.sd c).mpr (.inr (.inr ⟨rfl,two⟩)),fun v => dc v.1⟩
  have x : (d,c) ∈ (u.play false (c,k)).moves := by
    apply toBoard
    rw [view_play o]
    exact legal.mpr ⟨h.stage.choice m,r⟩
  have eq : view (pairPlay u c k d c) = answer (view u) c k d c := by
    rw [pairPlay,view_play x,view_play o]
    rfl
  have low (i : Sq) :
      charge u i ≤ charge (pairPlay u c k d c) i + (if i=d then 1 else 0) := by
    have p := cost_step o false i
    have q := cost_step x true i
    unfold pairPlay
    simp at p q
    omega
  refine ⟨by rw [eq];exact h.stage.first op m two,by rw [eq];exact arrived,?_,?_,?_,?_⟩
  · intro i j i4 hj
    rw [pairPlay,grid_play x,grid_play o]
    obtain ⟨⟨j4,jc⟩,jd⟩ := h.stage.aw _ hj
    have jk := h.stage.sp _ m
    unfold pair at jk
    exact ⟨⟨h.openAll i j i4 hj,by grind⟩,fun e => jc e.2⟩
  · intro i
    have z := low i
    by_cases eq : i=d <;> simp [eq] at z
    · subst i
      have := h.prepare two
      omega
    have := h.basic i
    omega
  · intro i hi
    have := h.cold i hi
    have ne := (h.stage.aw i hi).2
    have b := low i
    rw [ite_eq_right ne] at b
    omega
  have := Attack.drop m
  omega

theorem Setup.second_lower (h : Setup u c d A S) (m : S k)
    (num : size A=n+1) :
    ¬ Force (2*(n+3)) true (u.play false (c,k)) := by
  have leg := h.offer (.inr m)
  let w := u.play false (c,k)
  have low (i : Sq) : charge u i ≤ charge w i := by
    simpa [w] using cost_step leg false i
  have all (i j : Sq) (i4 : i≠4) (hj : A j) : grid w i j := by
    obtain ⟨⟨j4,_⟩,jd⟩ := h.stage.aw j hj
    have e := h.stage.sp _ m
    rw [show grid w = _ from grid_play leg false]
    exact ⟨h.openAll i j i4 hj,by unfold pair at e; grind⟩
  have amp : Ample (n+1) (grid w) A (fun _ => False) := by
    have sz := h.stage.full
    rw [view_slots] at sz
    refine ⟨by omega,?_,?_⟩
    · intro p hp
      have p4 := (h.stage.aw p hp).1.1
      refine ⟨all p p p4 hp,?_⟩
      have room := h.stage.stock.vacantD p (h.stage.aw p hp) (.inl hp)
      rw [view_slots] at room
      refine ⟨d,Ne.symm (h.stage.aw p hp).2,?_⟩
      rw [show grid w = _ from grid_play leg false]
      exact ⟨room,fun z => (h.stage.aw p hp).1.2 z.1⟩
    intro i
    by_cases eq : i=4
    · subst i
      right
      intro j hj
      rw [show grid w = _ from grid_play leg false] at hj
      exact (sz j hj.1).elim
    left
    rw [← num]
    exact size_mono fun j hj => ⟨all i j eq hj,hj⟩
  exact amp.two (fun i => Nat.le_trans (h.basic i) (low i))
    (fun i hi => Nat.le_trans (h.cold i hi) (low i))

theorem Setup.exact (h : Setup u c d A S) (op : Opposite c d) (m : S k)
    (one : size S=1) (num : size A=4) (line : ReadyLine c d A) :
    (c,k) ∈ u.moves ∧ Force 13 true (u.play false (c,k)) ∧
    ∀ n<13, ¬Force n true (u.play false (c,k)) := by
  refine ⟨h.offer (.inr m),?_,?_⟩
  · rw [plain_equiv,view_play (h.offer (.inr m))]
    exact h.stage.sprint op m one line
  intro n lt win
  exact h.second_lower (n:=3) m num (win.weaken (by omega))

/-- p, q are the first and second ordinary destinations, i is the first special.
The openings are listed in chronological order from left to right. -/
inductive Order
  | first | middle | last

def normal (u : Board) (c p : Sq) := pairPlay u c p p c
def special (u : Board) (c d i : Sq) := pairPlay u c i d c

def at23 (path : List Sq) (c d i p q : Sq) : Order → Board
  | .first => normal (normal (special (at17 path c) c d i) c p) c q
  | .middle => normal (special (normal (at17 path c) c p) c d i) c q
  | .last => special (normal (normal (at17 path c) c p) c q) c d i

theorem setup23 (nd : path.Nodup) (nc : 4∉path) (len : path.length=7)
    (op : Opposite c d) (fresh : c∉path)
    (fi : pair 4 d i) (xp : ordinary c d p) (xq : ordinary c d q) (qp : q≠p) (seq : Order) :
    Setup (at23 path c d i p q seq) c d
      (without (without (ordinary c d) p) q) (without (pair 4 d) i) := by
  have h := setup17 nd nc len op fresh
  have two := num_pair op.1.2.1
  have m : without (ordinary c d) p q := ⟨xq,qp⟩
  cases seq with
  | first => exact ((h.first op fi two).normal op xp).normal op m
  | middle => exact ((h.normal op xp).first op fi two).normal op m
  | last => exact ((h.normal op xp).normal op m).first op fi two

theorem drop24 (nd : path.Nodup) (nc : 4∉path) (len : path.length=7)
    (op : Opposite c d) (fresh : c∉path)
    (fi : pair 4 d i) (sj : pair 4 d j) (ji : j≠i)
    (xp : ordinary c d p) (xq : ordinary c d q) (qp : q≠p)
    (line : through p q d) (seq : Order) :
    let w := at23 path c d i p q seq
    (c,j) ∈ w.moves ∧ Force 13 true (w.play false (c,j)) ∧
    ∀ n<13, ¬Force n true (w.play false (c,j)) := by
  have h := setup23 nd nc len op fresh fi xp xq qp seq
  have total := op.ordinary6
  have f := Attack.drop xp
  have g := Attack.drop (show without (ordinary c d) p q from ⟨xq,qp⟩)
  have r := num_pair op.1.2.1
  have s := Attack.drop fi
  apply h.exact op ⟨sj,ji⟩ (by omega) (by omega)
  obtain ⟨_,dp,dk,l,hl,lp,lq,ld⟩ := line
  refine ⟨l,hl,?_⟩
  intro z hz
  unfold touches at lp lq ld hz
  unfold without
  grind

set_option synthInstance.maxSize 1000 in
set_option maxHeartbeats 4000000 in
theorem opposites : ∀ c d : Sq, Opposite c d ↔ c≠4 ∧ c.val+d.val=8 := by
  unfold Opposite different touches trio ordinary outer others
  decide +kernel

/-- Opposite labels in numerical form. Both orders of the two special moves. -/
theorem both23 (nd : path.Nodup) (nc : 4∉path) (len : path.length=7)
    (c4 : c≠4) (sum : c.val+d.val=8) (fresh : c∉path)
    (fi : pair 4 d i) (sj : pair 4 d j) (ji : j≠i)
    (ok : ordinary c d k) :
    let w := ply21 path c d i j
    (d,k) ∈ w.moves ∧ ∀ r, r=c ∨ r=d →
      (k,r) ∈ (putO w d k).moves ∧ Can 20 false (answer w d k k r) :=
  choice23 nd nc len ((opposites c d).mpr ⟨c4,sum⟩) fresh fi sj ji ok

/-- Exactly 13 more plies. Quantify over all orders of the first eight exits,
both special orders and all three placements of the first special. -/
theorem exact37 (nd : path.Nodup) (nc : 4∉path) (len : path.length=7)
    (c4 : c≠4) (sum : c.val+d.val=8) (fresh : c∉path)
    (fi : pair 4 d i) (sj : pair 4 d j) (ji : j≠i)
    (xp : ordinary c d p) (xq : ordinary c d q) (qp : q≠p)
    (line : through p q d) (seq : Order) :
    let w := at23 path c d i p q seq
    (c,j) ∈ w.moves ∧ Force 13 true (w.play false (c,j)) ∧
    ∀ n<13, ¬Force n true (w.play false (c,j)) :=
  drop24 nd nc len ((opposites c d).mpr ⟨c4,sum⟩) fresh fi sj ji xp xq qp line seq

#print axioms both23
#print axioms exact37
#print axioms opposites
#print axioms drop24

end Shift
end
end UT3.Kernel
