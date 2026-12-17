import UT3.Kernel.Interchange

/-! A physical fork position is uniquely identified by b, the last centre exit, and k, the current destination. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Optimal
open Prefix Late Shift Three Cross Attack

variable {n t : Nat} {x : Bool} {z : Plain} {u : Board} {past rest plan : List Move}
    {A B D : Player} {m : Move}


variable {b d f g i j k p : Sq} {path : List Sq} {K : Sites} {m₁ m₂ m₃ m₄ : Move}

def earlyBoard (js : List Sq) : Plain := run (returns js) false (start.play true (4,4))
def on17 (js : List Sq) (b : Sq) := answer (earlyBoard js) 4 b b b
def on22 (js : List Sq) (b d k : Sq) :=
  putO (answer (answer (on17 js b) b 4 d b) b d d d) d k

theorem eq17 {q : List Sq} (b4 : b≠4) (h : Tuples (others 4 b) 7 path)
    (g : Tuples (others 4 b) 7 q) : on17 path b=on17 q b := by
  have correct (l : List Sq) (t : Tuples (others 4 b) 7 l) :
      ∀ i, i∈l ↔ others 4 b i := by
    have nc : 4∉l := fun h => (t.2.2 _ h).1 rfl
    have fresh : b∉l := fun h => (t.2.2 _ h).2 rfl
    have n := (path_standard t.2.1 nc).2
    exact all_seven (P:=used l) nc b4 fresh (n.trans t.1)
  have a := (List.perm_ext_iff_of_nodup h.2.1 g.2.1).mpr
    (fun i => (correct path h i).trans (correct q g i).symm)
  have nc : 4∉path := fun z => (h.2.2 _ z).1 rfl
  have s : Same (earlyBoard path) (earlyBoard q) := same_start a nc _
  unfold on17 answer putO
  rw [s.play]

theorem spine_at (op : Opposite b d)
    (order : i=4 ∧ j=d ∨ i=d ∧ j=4) :
    board (spine path b d i j k)=on22 path b d k := by
  have fb := op.1.1
  have fd := op.1.2.1
  have bd := op.1.2.2
  have both : ¬(rest21 b i j 4 ∨ rest21 b i j d) := by
    unfold rest21 rest19 firstK without;grind
  have eq : reply19 b d i=(d,b) := by unfold reply19;grind
  have et : reply21 b d i j=(d,d) := by unfold reply21;grind
  simp only [board,spine,tail22,source22,eq,et,both,ite_false]
  rw [run, Bool.not_true, run_out]
  change putO (answer (answer (on17 path b) b i d b) b j d d) d k=_
  rcases order with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  rw [swapO _ bd];rfl

theorem early (p4 : p≠4) (nc : 4∉path) :
    (earlyBoard path).spot p p=0 ∧ (p∈path → (earlyBoard path).spot p 4=1) := by
  have keep (l : List Sq) (z : Plain) (no : 4∉l) (empty : z.spot p p=0) :
      (run (returns l) false z).spot p p=0 ∧
        (p∈l ∨ z.spot p 4=1 → (run (returns l) false z).spot p 4=1) := by
    induction l generalizing z with
    | nil => simp [run,returns,empty]
    | cons j js ih =>
      simp only [List.mem_cons,not_or] at no
      change (run (returns js) false (answer z 4 j j 4)).spot p p=0 ∧
        (p∈j::js ∨ z.spot p 4=1 → (run (returns js) false (answer z 4 j j 4)).spot p 4=1)
      have e : (answer z 4 j j 4).spot p p=0 := by
        simp [answer,putO,putX,Plain.play,p4,empty]
      have g := ih _ no.2 e
      refine ⟨g.1,?_⟩
      intro h;apply g.2
      simp only [List.mem_cons] at h
      simp [answer,putO,putX,Plain.play,p4,color]
      grind
  have h := keep path (start.play true (4,4)) nc (by simp [start,Plain.play,p4])
  exact ⟨h.1,fun a => h.2 (.inl a)⟩


theorem center_mark (op : Opposite b d) (wk : ordinary b d k) (p4 : p≠4) :
    (on22 path b d k).spot p 4 =
        if p=b then 2 else (earlyBoard path).spot p 4 := by
  obtain ⟨fb,fd,bd⟩ := op.1
  have k4 := wk.1.1
  simp only [on22,on17,answer,putX,putO,Plain.play,color]
  grind

theorem active_k (_op : Opposite b d) (wk : ordinary b d k) (nc : 4∉path) :
    (on22 path b d k).active=some k := by
  have ne := wk.1.1
  have kb := wk.1.2
  have kd := wk.2
  have z : slots (on22 path b d k) k k := by
    simp [on22,on17,answer,putX,putO,slots,Plain.play,ne,kb,kd,(early ne nc).1]
  exact (active_step _ false d k).trans (aim_open z)

theorem full (b4 : b≠4) (h : Tuples (others 4 b) 7 path) (p4 : p≠4) (pb : p≠b) :
    p∈path := by
  have nc : 4∉path := fun z => (h.2.2 _ z).1 rfl
  have fresh : b∉path := fun z => (h.2.2 _ z).2 rfl
  have n := (path_standard h.2.1 nc).2
  exact (all_seven (P:=used path) nc b4 fresh (n.trans h.1) p).mpr ⟨p4,pb⟩

theorem position_iff {q : List Sq} {a c x : Sq} (op : Opposite b d) (op' : Opposite a c)
    (t : Tuples (others 4 b) 7 path) (u : Tuples (others 4 a) 7 q)
    (wk : ordinary b d k) (wx : ordinary a c x) :
    on22 path b d k=on22 q a c x ↔ b=a ∧ k=x := by
  have b4 := Ne.symm op.1.1
  have a4 := Ne.symm op'.1.1
  have nc : 4∉path := fun z => (t.2.2 _ z).1 rfl
  have no : 4∉q := fun z => (u.2.2 _ z).1 rfl
  constructor
  · intro eq
    have same : b=a := by
      apply Classical.byContradiction
      intro ba
      have p := full a4 u b4 ba
      have val := center_mark (path:=path) op wk b4
      rw [eq,center_mark op' wx b4,ite_eq_right ba,(early b4 no).2 p] at val
      simp at val
    have act := active_k op wk nc
    rw [eq,active_k op' wx no] at act
    exact ⟨same,(Option.some.inj act).symm⟩
  rintro ⟨rfl,rfl⟩
  have dc : d=c := Fin.ext (Nat.add_left_cancel
    (((opposites _ _).mp op).2.trans ((opposites _ _).mp op').2.symm))
  subst c
  unfold on22
  rw [eq17 b4 t u]

#print axioms position_iff


end Optimal
end
end UT3.Kernel
