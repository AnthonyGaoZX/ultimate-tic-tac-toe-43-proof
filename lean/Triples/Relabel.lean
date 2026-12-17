import Triples.Criterion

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

/- A relabelling that preserves lines in the forward direction.
Since the point set is finite, injectivity suffices for counting. -/

def Relabel (f : Sq → Sq) :=
  Function.Injective f ∧ ∀ a b c : Sq, through a b c → through (f a) (f b) (f c)

def Transitive (V : Type) [Table V] :=
  ∀ x y : V, ∃ f, Relabel f ∧ f x=y

def Steiner (V : Type) [Table V] := ∀ i : V, Universal i

def Independence (V : Type) [Table V] (m : Nat) :=
  (∃ S : SetV V, noLine S ∧ size S=m) ∧ (∀ T : SetV V, noLine T → size T ≤ m)

variable {f : Sq → Sq} {S T : SetV Sq} {a b c d i j : Sq} {m : Nat}

theorem inject_size (f : Sq → Sq) (image : ∀ i, S i → T (f i))
    (inj : ∀ i j, S i → S j → f i=f j → i=j) : size S ≤ size T := by
  have unique (l : List Sq) (nd : l.Nodup) (sub : ∀ i, i∈l → S i) :
      (l.map f).Nodup := by
    induction l with
    | nil => simp
    | cons x l ih =>
      obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
      rw [List.map_cons,List.nodup_cons]
      have ok : ∀ i, i∈l → S i := fun i h => sub i (by simp [h])
      refine ⟨?_,ih rest ok⟩
      intro mem
      obtain ⟨i,hi,eq⟩ := List.mem_map.mp mem
      have same := inj i x (ok i hi) (sub x (by simp)) eq
      exact fresh (same ▸ hi)
  have mono : (members S).map f ⊆ members T := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact (mem_members _ _).mpr (image _ ((mem_members _ _).mp hx))
  have nd := unique _ (members_nodup S) (fun i => (mem_members _ _).mp)
  have le := nd.length_le_of_subset mono
  simpa [members_size] using le

theorem Relabel.card (fok : Relabel f) (S : Sites) :
    size (fun x => S (f x)) = size S := by
  have weak (T : Sites) : size (fun x => T (f x)) ≤ size T :=
    inject_size f (fun _ h => h) (fun _ _ _ _ eq => fok.1 eq)
  have := weak S
  have := weak (fun i => ¬S i)
  have := complement S
  have := complement (fun i => S (f i))
  omega

theorem noLine.excludes (ok : noLine S) (ln : through a b c)
    (ha : S a) (hb : S b) (hc : S c) : False := by
  obtain ⟨ab,ca,cb,l,hl,la,lb,lc⟩ := ln
  apply ok l hl
  intro i hi
  unfold touches at *
  grind

theorem on_line {l : Line} (hl : l∈lines) : through l.1 l.2.1 l.2.2 := by
  have ds := Table.three l hl
  exact ⟨ds.1,Ne.symm ds.2.1,Ne.symm ds.2.2,l,hl,.inl rfl,.inr (.inl rfl),.inr (.inr rfl)⟩

theorem Relabel.pull (fok : Relabel f) (ok : noLine S) : noLine (fun i => S (f i)) := by
  intro l hl hit
  have z := fok.2 _ _ _ (on_line hl)
  obtain ⟨x,y,w⟩ := (touch_three _).mp hit
  exact ok.excludes z x y w

theorem other (a : Sq) : ∃ b, a≠b := by
  obtain ⟨i,_,ne⟩ := pick (S:=fun i : Sq => True ∧ i≠a) (by
    have len := drop_eq (S:=fun _ : Sq => True) (p:=a) trivial
    rw [size_all] at len
    omega)
  exact ⟨i,Ne.symm ne⟩

theorem Independence.two (I : Independence Sq m) : 2 ≤ m := by
  obtain ⟨x,_⟩ := somePoint (Sq:=Sq)
  obtain ⟨y,xy⟩ := other x
  have two := I.2 _ (noLine.pair x y)
  rw [num_pair xy] at two
  exact two

theorem flip_last (h : through a b c) : through a c b := by
  obtain ⟨ab,ca,cb,l,hl,la,lb,lc⟩ := h
  exact ⟨Ne.symm ca,Ne.symm ab,Ne.symm cb,l,hl,la,lc,lb⟩

theorem paired (uni : Universal i) (hi : S i)
    (ok : ∀ x y, through i x y → S x → ¬S y) :
    2*size S ≤ Dim+4 := by
  have partner (p : Sq) : ∃ q, p≠i → through i p q := by
    by_cases eq : p=i
    · exact ⟨p,fun z => (z eq).elim⟩
    obtain ⟨q,hq⟩ := uni p (Ne.symm eq)
    exact ⟨q,fun _ => hq⟩
  let f (p : Sq) := Classical.choose (partner p)
  have key (p : Sq) (ne : p≠i) : through i p (f p) := Classical.choose_spec (partner p) ne
  have maps : ∀ j, S j ∧ j≠i → ¬S (f j) := fun j z => ok _ _ (key _ z.2) z.1
  have inj (x y : Sq) (sx : S x ∧ x≠i) (sy : S y ∧ y≠i) (eq : f x=f y) : x=y := by
    have a := flip_last (key _ sx.2)
    rw [eq] at a
    exact small_iff.mp (one_third i (f y)) _ _ a (flip_last (key _ sy.2))
  have bound := inject_size (S:=fun x => S x ∧ x≠i) (T:=fun x => ¬S x) f maps inj
  have := complement S
  have := drop_eq hi
  omega

theorem Independence.bound (I : Independence Sq m) (sts : Steiner Sq) : 2*m ≤ Dim+4 := by
  obtain ⟨S,ok,num⟩ := I.1
  by_cases pos : 0 < size S
  · obtain ⟨x,hx⟩ := pick pos
    have q := paired (sts x) hx (fun _ _ h u v => ok.excludes h hx u v)
    omega
  omega

theorem pairing_off (sts : Steiner Sq) (ln : through a b d) (sub : ∀ i, T i → others a b i)
    (td : T d) (ok : noLine T) : 2*size T ≤ Dim+2 := by
  have link := swap_through (flip_last ln)
  have na : ¬T a := fun q => (sub _ q).1 rfl
  have nb : ¬T b := fun q => (sub _ q).2 rfl
  have nt (x y) (z : through d x y) (sx : T x ∨ x=a) (sy : T y ∨ y=a) : False := by
    rcases sx with tx|rfl
    · rcases sy with ty|rfl
      · exact ok.excludes z td tx ty
      have same := small_iff.mp (one_third d _) _ _ (flip_last z) link
      exact nb (same ▸ tx)
    have same := small_iff.mp (one_third d _) _ _ z link
    have := ln.1
    grind
  have c := paired (S:=fun i => T i ∨ i=a) (sts d) (.inl td) nt
  rw [insert_eq na] at c
  omega

end
end Triples
