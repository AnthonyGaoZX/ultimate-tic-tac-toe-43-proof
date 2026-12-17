import Triples.Arena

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

def links (e : Grid) (a b : Sq) (I : Prop) : Grid :=
  fun i j => e i j ∨ I ∧ ((i=a ∧ j=b) ∨ (i=b ∧ j=a))

def safePair (a b : Sq) (A : Prop) (F : Sites) (v : Profile) : Prop :=
  noLine (fun i => (i=a ∧ A) ∨ i=b ∨ (others a b i ∧ 2 ≤ v i ∧ (F i → 3 ≤ v i)))

def allowed (a b c : Sq) (A : Prop) : Sites :=
  fun i => (i=a ∧ A) ∨ i=b ∨ i=c

def protectedSet (S : Sites) (v : Profile) : Prop :=
  noLine (fun i => S i ∨ 2 ≤ v i)

variable {e : GridV Sq} {a b c i : Sq} {A I : Prop} {n d : Nat} {v : ProfileV Sq} {S F : SetV Sq}

theorem safePair.add (h : safePair a b A F v) (take : i=a ∨ i=b) :
    safePair a b A F (Triples.add i v) := by
  apply noLine.sub h
  intro j
  unfold others Triples.add
  split <;> grind

theorem safePair.zero (a b : Sq) (A : Prop) : safePair a b A F nilV := by
  apply (noLine.pair a b).sub
  unfold nilV pair
  grind

theorem protectedSet.keep (h : protectedSet S v) (hi : S i) (d : Nat) :
    protectedSet S (inc i d v) := by
  apply noLine.sub h
  intro j
  unfold inc
  split <;> grind

theorem protectedSet.reduce (h : protectedSet (allowed a b c A) v) :
    safePair a b A F v := by
  apply noLine.sub h
  unfold allowed
  grind

theorem protectedSet.only (ok : noLine S) (hi : S i) (alone : Alone i v) :
    protectedSet S v := by
  apply ok.sub
  intro j hj
  by_cases e : j=i
  · exact e.symm ▸ hi
  have := alone j e
  grind

theorem oneway {P : Goal} (h : Arena e a b c) (bc : ¬ e b c)
    (time : n ≤ outlay e a b c + 1)
    (ok : noLine (allowed a b c A))
    (play : Race n (edge e b a) (some b) P) :
    ∃ v, P v ∧ protectedSet (allowed a b c A) v := by
  rcases finish_b h play with ⟨v,hv,alone⟩|⟨w,d,hw,sub,_,eq,leq,reply⟩
  · exact ⟨v,hv,protectedSet.only ok (Or.inr (.inl rfl)) alone⟩
  have bound : n-(d+1) ≤ outlay w a b c := by omega
  have contains : ∀ i, allowed a b c A i → trio a b c i := by
    unfold allowed trio
    grind
  obtain ⟨v,hv,s⟩ := hw.toCore.pivot (fun t => bc (sub t)) bound contains ok _ reply
  exact ⟨inc b (d+1) v,hv,protectedSet.keep s (Or.inr (.inl rfl)) _⟩

theorem after_ca {P : Goal} (h : Arena e a b c) (bc : ¬ e b c)
    (time : n ≤ outlay e a b c + bit I)
    (ok : noLine (allowed a b c A))
    (play : Replies n (links e a b I) (aim (links e a b I) a) P) :
    ∃ v, P v ∧ protectedSet (allowed a b c A) v := by
  by_cases yes : I
  · have eq : links e a b I = edge (edge e b a) a b := by
      apply grid_eq
      unfold edge links
      grind
    have ab := h.diff.1
    have gone : ¬edge e b a a b := by
      have := h.dead b
      unfold edge
      grind
    rw [eq] at play
    have next := play.next (r:=b) (Or.inr ⟨rfl,rfl⟩)
      ⟨a,Or.inl (Or.inr ⟨rfl,rfl⟩),by grind⟩
    rw [remove_edge gone] at next
    rw [bit_true yes] at time
    exact oneway h bc (by omega) ok next
  · have eq : links e a b I = e := by apply grid_eq; simp [links,yes]
    rw [eq,aim_empty h.dead] at play
    rw [bit_false yes, Nat.add_zero] at time
    exact h.toCore.pivot bc time (a:=a) (by unfold allowed trio; grind) ok P play

theorem diversion (h : Arena e a b c) (bc : ¬e b c)
    (time : n ≤ outlay e a b c + bit I + 1)
    (ok : noLine (allowed a b c A)) :
    Defend n (edge (edge (links e a b I) c a) c c)
      (aim (edge (edge (links e a b I) c a) c c) c) (safePair a b A F) := by
  intro P reply
  have ac := h.diff.2.1
  have be := h.ne
  have cc := h.cc
  have closed : ¬e c a := fun t => h.dead _ ((h.sym _ _).mp t)
  have unused : ¬edge (links e a b I) c a c c := by unfold edge links; grind
  have launch := reply.next (r:=c) (Or.inr ⟨rfl,rfl⟩)
    ⟨a,Or.inl (Or.inr ⟨rfl,rfl⟩),by grind⟩
  rw [remove_edge unused] at launch
  have loop : ¬ links e a b I c c := by unfold links; grind
  have zero : ¬links e a b I c a := by unfold links; grind
  have mirror : ∀ i, links e a b I c i → links e a b I i c := by
    intro j
    have := h.sym c j
    unfold links
    grind
  rcases leave (Ne.symm ac) loop zero mirror launch with ⟨v,hv,alone⟩|⟨D,sub,leq,tail⟩
  · exact ⟨v,hv,(protectedSet.only ok (Or.inr (.inr rfl)) alone).reduce⟩
  have sub' : ∀ i, D i → e c i := by unfold links at sub; grind
  have calcD := h.countRight sub'
  have same : clip (links e a b I) c D = links (clip e c D) a b I := by
    apply grid_eq
    unfold links clip
    grind
  rw [same] at tail
  have t : n-(size D+1) ≤ outlay (clip e c D) a b c + bit I := by omega
  obtain ⟨v,hv,safe⟩ := after_ca (h.clipRight D) (fun p => bc p.1) t ok tail
  exact ⟨inc c (size D+1) v,hv,(safe.keep (Or.inr (.inr rfl)) _).reduce⟩


end
end Triples
