import UT3.Kernel.AfterSend

/-! Transitions at b until the second special exit. K is the set of all remaining exits at b. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Three
open Guard Late

variable {a b c d f g h i j k p q r t x y z : Sq} {m n l : Nat} {Z U W S T R V L : Sites}
    {v : Profile} {e w : Grid} {B : Goal} {u : Board} {z' : Tile} {o : Option Sq} {turn : Bool}


open Prefix Shift Attack
variable {K : Sites} {path : List Sq}

def reg (K : Sites) (d : Sq) := without (without K 4) d
def spec (K : Sites) (d : Sq) : Sites := fun i => K i ∧ pair 4 d i
def firstK (b : Sq) : Sites := fun i => i≠b

structure Frame (u : Board) (b d : Sq) (K : Sites) : Prop where
  op : Opposite b d
  nb : ¬K b
  setup : Setup u b d (reg K d) (spec K d)
  unopened : K 4 → OpenB u b (without K 4)
  released : ¬K 4 → K d ∧ AwaitD u b d (without K d)

theorem Frame.begin (nd : path.Nodup) (nc : 4∉path) (len : path.length=7)
    (op : Opposite b d) (fresh : b∉path) : Frame (at17 path b) b d (firstK b) := by
  have b4 := Ne.symm op.1.1
  have bd := op.1.2.2
  have fb := op.1.1
  have re : reg (firstK b) d = ordinary b d := by
    funext;unfold reg firstK without ordinary outer others;grind
  have sp : spec (firstK b) d = pair 4 d := by funext;unfold spec firstK pair;grind
  have all : without (firstK b) 4 = others 4 b := by funext;unfold without firstK others;grind
  refine ⟨op,fun no => no rfl,?_,?_,fun no => (no fb).elim⟩
  · rw [re,sp];exact setup17 nd nc len op fresh
  intro _
  rw [all]
  exact ⟨initial nd nc len b4 fresh,Stamp.begin nd nc len b4 fresh⟩

theorem Frame.moves (s : Frame u b d K) (i j : Sq) :
    (i,j)∈u.moves ↔ i=b ∧ K j := by
  by_cases ff : K 4
  · rw [(s.unopened ff).moves];unfold without;grind
  obtain ⟨kd,w⟩ := s.released ff
  rw [w.moves];unfold without;grind

theorem Frame.left (s : Frame u b d K) : ExactLeft (2*(5+size K)) false u := by
  by_cases ff : K 4
  · have val := (s.unopened ff).1.time
    have drop : size (without K 4)+1=size K := drop_eq ff
    rw [show 5+size K=6+size (without K 4) by omega]
    exact val
  obtain ⟨kd,w⟩ := s.released ff
  have drop : size (without K d)+1=size K := drop_eq kd
  rw [show 5+size K=6+size (without K d) by omega]
  exact holdD w.1 w.2

def rule (b d : Sq) (K : Sites) (k : Sq) : Move :=
  if k=4 then (if K d then (d,b) else (d,d))
  else if k=d ∧ ¬K 4 then (d,d) else (k,b)

def nextBoard (u : Board) (b d : Sq) (K : Sites) (k : Sq) :=
  (u.play false (b,k)).play true (rule b d K k)

def Out (u : Board) (b d : Sq) (K : Sites) :=
  ((K 4 ∨ K d) → Frame u b d K) ∧
  ((¬K 4 ∧ ¬K d) → Duel u b d K (ordinary b d))

theorem Frame.out (s : Frame u b d K) : Out u b d K :=
  ⟨fun _ => s,fun no => (no.2 (s.released no.1).1).elim⟩

theorem Frame.keep (s : Frame u b d K) (ok : K k) (k4 : k≠4) (kd : k≠d) :
    Response (u.play false (b,k)) (2*(4+size K)) (rule b d K k) ∧
    Out (nextBoard u b d K k) b d (without K k) := by
  have re : reg (without K k) d = without (reg K d) k := by
    funext;unfold reg without;grind
  have sp : spec (without K k) d = spec K d := by funext;unfold spec without pair;grind
  have tx : Setup (pairPlay u b k k b) b d (reg (without K k) d) (spec (without K k) d) := by
    rw [re,sp];exact s.setup.normal s.op ⟨⟨ok,k4⟩,kd⟩
  have nb : ¬without K k b := fun z => s.nb z.1
  have eq : rule b d K k=(k,b) := by simp [rule,k4,kd]
  rw [nextBoard,eq]
  by_cases ff : K 4
  · have drop : size (without K 4)+1=size K := drop_eq ff
    obtain ⟨r,new⟩ := (s.unopened ff).next (k:=k) ⟨ok,k4⟩
    have same : without (without K 4) k = without (without K k) 4 := by funext;unfold without;grind
    rw [same] at new
    rw [show 4+size K=5+size (without K 4) by omega]
    exact ⟨r,Frame.out ⟨s.op,nb,tx,fun _ => new,fun no => (no ⟨ff,Ne.symm k4⟩).elim⟩⟩
  obtain ⟨dd,w⟩ := s.released ff
  have drop : size (without K d)+1=size K := drop_eq dd
  obtain ⟨r,new⟩ := w.next (k:=k) ⟨ok,kd⟩
  have same : without (without K d) k = without (without K k) d := by funext;unfold without;grind
  rw [same] at new
  rw [show 4+size K=5+size (without K d) by omega]
  exact ⟨r,Frame.out ⟨s.op,nb,tx,fun z => (ff z.1).elim,fun _ => ⟨⟨dd,Ne.symm kd⟩,new⟩⟩⟩


def FreeOK (u : Board) (b d : Sq) (K : Sites) :=
  K 4 → ∀ m, Best (u.play false (b,4)) (2*(4+size K)) m ↔ m=rule b d K 4

theorem Frame.firstSetup (s : Frame u b d K) (ff : K 4) (dd : K d)
    (sk : pair 4 d k) :
    Setup (pairPlay u b k d b) b d (reg (without K k) d) (spec (without K k) d) := by
  have re : reg (without K k) d = reg K d := by
    unfold pair at sk;funext;unfold reg without;grind
  have sp : spec (without K k) d = without (spec K d) k := by
    funext;unfold spec without;grind
  have full : spec K d=pair 4 d := by funext;unfold spec pair;grind
  rw [re,sp]
  exact s.setup.first s.op ⟨by unfold pair at sk;grind,sk⟩ (by rw [full];exact num_pair s.op.1.2.1)

theorem Frame.first (s : Frame u b d K) (ff : K 4) (dd : K d)
    (sk : pair 4 d k) (ok : k=4 → FreeOK u b d K) :
    Response (u.play false (b,k)) (2*(4+size K)) (rule b d K k) ∧
    Out (nextBoard u b d K k) b d (without K k) := by
  have tx := s.firstSetup ff dd sk
  have nb : ¬without K k b := fun z => s.nb z.1
  have drop : size (without K 4)+1=size K := drop_eq ff
  have pd := s.op.1.2.1
  have ud : without K 4 d := ⟨dd,Ne.symm pd⟩
  have eq : rule b d K k=(d,b) := by rcases sk with e|e <;> simp [rule,e,dd,ff]
  rw [nextBoard,eq,show 4+size K=5+size (without K 4) by omega]
  rcases sk with e|e
  · subst k
    have only := ok rfl ff
    rw [eq,show 4+size K=5+size (without K 4) by omega] at only
    obtain ⟨r,new⟩ := (s.unopened ff).first s.op ud only
    exact ⟨r,Frame.out ⟨s.op,nb,tx,fun z => (z.2 rfl).elim,fun _ => ⟨ud,new⟩⟩⟩
  subst k
  obtain ⟨r,new⟩ := (s.unopened ff).next ud
  have same : without (without K 4) d = without (without K d) 4 := by funext;unfold without;grind
  rw [same] at new
  exact ⟨r,Frame.out ⟨s.op,nb,tx,fun _ => new,fun no => (no ⟨ff,pd⟩).elim⟩⟩

theorem OpenB.once (s : OpenB u b U) (op : Opposite b d) (nd : ¬U d) : Once u b d 4 U := by
  have sub := s.1.sub
  have any : ∀ i, U i → ordinary b d i :=
    fun i hi => ⟨sub _ hi,fun eq => nd (eq ▸ hi)⟩
  refine ⟨op,.inl rfl,any,?_,s.1.act,s.1.basic,s.1.two,s.1.ban⟩
  rw [s.1.slots]
  apply grid_eq
  have bd := op.1.2.2
  have fd := op.1.2.1
  unfold others at sub
  unfold circle beforeSecond edge wheel fans ordinary outer others;grind

theorem noHot (op : Opposite b d) (sub : ∀ i, U i → ordinary b d i)
    (many : 5 ≤ size U) : ¬ReadyLine b d U := by
  let W := ordinary b d
  let H : Sites := fun i => W i ∧ ¬U i
  have small : size H ≤ 1 := by
    have eq : size (fun i => W i ∧ U i) = size U := size_eq (by unfold W;grind)
    have p := partition W U
    have six : size W=6 := op.ordinary6
    unfold H
    omega
  rintro ⟨l,hl,h⟩
  by_cases hot : 0 < size H
  · obtain ⟨p,hp⟩ := pick hot
    exact noLine.pair d p l hl fun i hi => (h i hi).imp_right fun f => small_iff.mp small i p f hp
  exact noLine.pair d b l hl fun i hi => .inl ((h i hi).resolve_right (fun y =>
    hot (size_pos (S:=H) (p:=i) y)))



theorem Frame.second (s : Frame u b d K) (ok : K k) (sk : pair 4 d k)
    (last : ¬(K 4 ∧ K d)) :
    Once u b d k (without K k) ∧ reg K d=without K k ∧ size (spec K d)=1 := by
  have regEq : reg K d=without K k := by
    unfold pair at sk
    funext;unfold reg without;grind
  have one : size (spec K d)=1 := by
    have eq : spec K d=(fun i => i=k) := by
      unfold pair at sk
      funext;unfold spec pair;grind
    rw [eq]
    have q := size_pos (S:=fun i => i=k) (p:=k) rfl
    have r : size (fun i => i=k)≤1 := small_iff.mpr (fun _ _ a b => a.trans b.symm)
    omega
  refine ⟨?_,regEq,one⟩
  rcases sk with e|e
  · subst k; exact (s.unopened ok).once s.op (fun z => last ⟨ok,z.1⟩)
  subst k;exact (s.released (fun z => last ⟨z,ok⟩)).2.1

theorem Frame.last (s : Frame u b d K) (ok : K k) (sk : pair 4 d k)
    (last : ¬(K 4 ∧ K d)) (many : 6≤size K) (free : k=4 → FreeOK u b d K) :
    Response (u.play false (b,k)) (2*(4+size K)) (rule b d K k) ∧
    Out (nextBoard u b d K k) b d (without K k) := by
  obtain ⟨t,re,one⟩ := s.second ok sk last
  have drop : size (without K k)+1=size K := drop_eq ok
  have large : 5 ≤ size (without K k) := by omega
  have tx := s.setup
  rw [re] at tx
  have e := (t.endgame tx ⟨ok,sk⟩ one (by omega) (noHot s.op t.sub large)).2
  have eq : rule b d K k=(d,d) := by unfold rule;unfold pair at sk;grind
  rw [nextBoard,eq]
  refine ⟨?_,fun z => ?_,fun _ => t.second.2.2⟩
  · rw [show 4+size K=5+size (without K k) by omega]
    rcases sk with y|y
    · subst k
      have only := free rfl ok
      rw [eq,show 4+size K=5+size (without K 4) by omega] at only
      exact (s.unopened ok).free only e
    subst k
    exact (s.released (fun z => last ⟨z,ok⟩)).2.last e
  unfold pair at sk;unfold without at z;grind

theorem Frame.play (s : Frame u b d K) (many : 6≤size K) (ok : K k)
    (free : k=4 → FreeOK u b d K) :
    Response (u.play false (b,k)) (2*(4+size K)) (rule b d K k) ∧
    Out (nextBoard u b d K k) b d (without K k) := by
  by_cases sk : pair 4 d k
  · by_cases both : K 4 ∧ K d
    · exact s.first both.1 both.2 sk free
    exact s.last ok sk both many free
  exact s.keep ok (fun eq => sk (.inl eq)) (fun eq => sk (.inr eq))

#print axioms Frame.play


end Three
end
end UT3.Kernel
