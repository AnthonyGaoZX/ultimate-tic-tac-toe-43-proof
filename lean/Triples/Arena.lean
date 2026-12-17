import Triples.Core

namespace Triples
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000

variable {Sq : Type} [Table Sq]
local notation "Sites" => SetV Sq
local notation "Profile" => ProfileV Sq
local notation "Grid" => GridV Sq
local notation "Goal" => GoalV Sq
local notation "Line" => Triple Sq
local notation "lines" => (Table.lines (V:=Sq))
local notation "Dim" => (Table.extra (V:=Sq) + 4)

def edge (e : Grid) (p q : Sq) : Grid := fun i j => e i j ∨ i=p ∧ j=q
def outlay (e : Grid) (a b c : Sq) := costed e (outer a b c) b c

structure Arena (e : Grid) (a b c : Sq) : Prop extends Core e (outer a b c) b c where
  diff : different a b c
  bb : ¬e b b
  cc : ¬e c c

variable {e : GridV Sq} {a b c p q : Sq} {D : SetV Sq}

theorem Arena.make (diff : different a b c) (sym : Sym e)
    (no : emptyRow e a) (bb : ¬e b b) (cc : ¬e c c)
    (full : ∀ i j, outer a b c i → outer a b c j → e i j) : Arena e a b c := by
  refine ⟨⟨diff.2.2, by simp [outer,others], by simp [outer],
    num_outer diff, sym,?_, full⟩,diff,bb,cc⟩
  intro i j he
  have ia : i≠a := fun eq => no j (eq ▸ he)
  unfold outer others
  grind

theorem Arena.dead (h : Arena e a b c) : emptyRow e a := by
  intro j he
  have hx := h.cover a j he
  have hn := h.diff
  unfold outer others at hx
  unfold different at hn
  grind

theorem Arena.swap (h : Arena e a b c) : Arena e a c b := by
  have d := h.diff
  refine Arena.make ⟨d.2.1,d.1,Ne.symm d.2.2⟩ h.sym h.dead h.cc h.bb ?_
  intro i j hi hj
  apply h.full <;> unfold outer others at * <;> grind

theorem outlay_flip (h : Arena e a b c) : outlay e a c b = outlay e a b c := by
  have eq : outer a c b = outer a b c := by
    funext i
    apply propext
    unfold outer others
    grind
  unfold outlay costed
  rw [eq,propext (h.sym c b),Nat.add_comm (supply e _ c)]

theorem Arena.tickets (h : Arena e a b c) :
    outlay e a b c = size (e b) + supply e (outer a b c) c := by
  have eq : supply e (outer a b c) b = size (fun i => e b i ∧ i≠c) := by
    apply size_eq
    intro i
    have hi (v : e b i) := h.cover i b ((h.sym _ _).mp v)
    have nb := h.bb
    unfold outer others at *
    grind
  unfold outlay costed
  rw [eq]
  have := size_decomp (e b) c
  omega

theorem Arena.clipLeft (h : Arena e a b c) (D : Sites) : Arena (clip e b D) a b c := by
  apply Arena.make h.diff
  · intro x y
    have := h.sym x y
    unfold clip
    grind
  · exact fun j he => h.dead j he.1
  · exact fun z => h.bb z.1
  · exact fun z => h.cc z.1
  · intro i j hi hj
    exact ⟨h.full _ _ hi hj,fun z => hi.1.2 z.1,fun z => hj.1.2 z.1⟩

theorem Arena.clipRight (h : Arena e a b c) (D : Sites) : Arena (clip e c D) a b c :=
  (h.swap.clipLeft D).swap

theorem Arena.countLeft (h : Arena e a b c) (sub : ∀ i, D i → e b i) :
    outlay (clip e b D) a b c + size D = outlay e a b c := by
  have hc := h.clipLeft D
  rw [h.tickets,hc.tickets]
  have keep : supply (clip e b D) (outer a b c) c = supply e (outer a b c) c := by
    apply size_eq
    have ne := h.ne
    unfold clip outer others
    grind
  have reduce : size (clip e b D b) + size D = size (e b) := by
    have d := h.bb
    have eq : size (clip e b D b) = size (fun i => e b i ∧ ¬D i) := by
      apply size_eq
      unfold clip
      grind
    have equal : size (fun i => e b i ∧ D i) = size D := by apply size_eq; grind
    have := partition (e b) D
    omega
  rw [keep]
  omega

theorem Arena.countRight (h : Arena e a b c) (sub : ∀ i, D i → e c i) :
    outlay (clip e c D) a b c + size D = outlay e a b c := by
  rw [← outlay_flip (h.clipRight D), ← outlay_flip h]
  exact h.swap.countLeft sub

theorem leave {z : Sq} {n : Nat} {P : Goal}
    (ne : p≠z) (pp : ¬e p p) (gone : ¬e p z) (mirror : ∀ i, e p i → e i p)
    (play : Race n (edge e p z) (some p) P) :
    (∃ v, P v ∧ Alone p v) ∨
    ∃ D : Sites, (∀ i, D i → e p i) ∧ size D + 1 ≤ n ∧
      Replies (n-(size D+1)) (clip e p D) (aim (clip e p D) z) (wait P p (size D+1)) := by
  have used : ¬edge e p z p p := by simp [edge,pp,ne]
  have out : edge e p z p z := Or.inr ⟨rfl,rfl⟩
  have mir : ∀ i, i≠z → edge e p z p i → edge e p z i p := by unfold edge; grind
  rcases sweep used out mir play with early|⟨D,sub,leq,tail⟩
  · exact .inl early
  have eq : erase (clip (edge e p z) p D) p z = clip e p D := by
    apply grid_eq
    unfold clip erase edge
    grind
  rw [eq] at tail
  refine .inr ⟨D,?_,leq,tail⟩
  intro i hi
  have := sub i hi
  unfold edge at this
  grind

/-- The X escape ba sends O to a full field. -/
theorem finish_b {n : Nat} {P : Goal} (h : Arena e a b c)
    (play : Race n (edge e b a) (some b) P) :
    (∃ v, P v ∧ Alone b v) ∨
    ∃ (w : Grid) (d : Nat), Arena w a b c ∧ (w b c → e b c) ∧ (∀ i j, w i j → e i j) ∧
      outlay w a b c + d = outlay e a b c ∧ d+1 ≤ n ∧
      Replies (n-(d+1)) w none (wait P b (d+1)) := by
  have gone : ¬e b a := fun t => h.dead _ ((h.sym _ _).mp t)
  rcases leave (Ne.symm h.diff.1) h.bb gone (fun i => (h.sym _ _).mp) play with
    early|⟨D,sub,leq,tail⟩
  · exact .inl early
  have hw := h.clipLeft D
  rw [aim_empty hw.dead] at tail
  exact .inr ⟨_,_,hw,fun e => e.1,fun _ _ e => e.1,h.countLeft sub,leq,tail⟩

theorem remove_edge (gone : ¬ e p q) : erase (edge e p q) p q = e := by
  apply grid_eq
  unfold erase edge
  grind


end
end Triples
