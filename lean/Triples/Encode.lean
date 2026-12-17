import Triples.Packing

namespace Triples
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000

namespace Packing

open Quasigroup Quasigroup.Space
variable {X V E : Type} [Quasigroup.Space X]
variable {G : Cone.Graph V E}
local notation "q" => (List.length (Table.points (V:=X)))

open Twist
variable {f : V → X} {t : Nat}

def footprint (G : Cone.Graph V E) (f : V → X) : SetV X :=
  fun z => ∃ u, label G f u=z

def selected (G : Cone.Graph V E) (f : V → X) (x y : X) :=
  ∃ e, block x y = block (f (G.left e)) (f (G.right e))

def code (G : Cone.Graph V E) (f : V → X) : Mask X where
  flag := fun x y => decide (selected G f x y)
  sym_flag := by
    intro x y
    have eq : block x y = block y x := by
      funext z
      apply propext
      simp only [block,trio,comm y x]
      grind
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_iff,decide_eq_true_iff]
    simp only [selected,eq]
  inv_flag := by
    intro x y ne
    have eq : block x y = block x (op x y) :=
      reorder (Quasigroup.distinct ne).2.1 (.inl rfl) (.inr (.inr rfl))
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_iff,decide_eq_true_iff]
    simp only [selected,←eq]

theorem choose_iff (x y : X) : (code G f).flag x y = true ↔ selected G f x y :=
  decide_eq_true_iff

theorem on_edge {e : E} {z : X} (hz : block (f (G.left e)) (f (G.right e)) z) :
    footprint G f z := by
  rcases hz with rfl|rfl|rfl
  · exact ⟨.inl _,rfl⟩
  · exact ⟨.inl _,rfl⟩
  exact ⟨.inr e,rfl⟩

theorem supported (G : Cone.Graph V E) (f : V → X) :
    Supported (code G f) (footprint G f) := by
  intro x y _ h
  obtain ⟨e,eq⟩ := (choose_iff x y).mp h
  have sub (z : X) (mem : block x y z) : footprint G f z := on_edge (eq ▸ mem)
  exact ⟨sub x (.inl rfl),sub y (.inr (.inl rfl)),sub _ (.inr (.inr rfl))⟩

theorem foot_size (G : Cone.Graph V E) (f : V → X) :
    size (footprint G f) ≤ order G := by
  have sub : members (footprint G f) ⊆ (Cone.entries G).map (label G f) := by
    intro z hz
    obtain ⟨u,eq⟩ := (mem_members _ _).mp hz
    exact List.mem_map.mpr ⟨u,Cone.entries_all _ _,eq⟩
  have h := List.Nodup.length_le_of_subset (members_nodup _) sub
  simpa only [order,Cone.entries,members_size,List.length_map,List.length_append] using h

theorem to_line {C : List V} (cov : Cone.Covers G C) (f : V → X) :
    SetCover (code G f) (fun x => x ∈ C.map f) := by
  intro x y _ sel
  obtain ⟨e,eq⟩ := (choose_iff x y).mp sel
  have hit (z : X) (mem : block (f (G.left e)) (f (G.right e)) z)
      (hz : z ∈ C.map f) : x ∈ C.map f ∨ y ∈ C.map f ∨ op x y ∈ C.map f := by
    rw [←eq] at mem
    rcases mem with rfl|rfl|rfl
    · exact .inl hz
    · exact .inr (.inl hz)
    exact .inr (.inr hz)
  rcases cov e with l|r
  · exact hit _ (.inl rfl) (List.mem_map.mpr ⟨_,l,rfl⟩)
  exact hit _ (.inr (.inl rfl)) (List.mem_map.mpr ⟨_,r,rfl⟩)

def endpoint (G : Cone.Graph V E) : V ⊕ E → V
  | .inl i => i
  | .inr e => G.left e

theorem from_line (inj : Function.Injective (label G f)) {C : SetV X}
    (cov : SetCover (code G f) C) :
    ∃ L, Cone.Covers G L ∧ L.length=size C ∧ ∀ i, C (f i) → i ∈ L := by
  obtain ⟨v,_⟩ := Cone.vertex G
  let g := fun z => if h : footprint G f z then endpoint G (Classical.choose h) else v
  have rule (u : V ⊕ E) : g (label G f u) = endpoint G u := by
    have yes : footprint G f (label G f u) := ⟨u,rfl⟩
    unfold g
    rw [dite_eq_left yes,inj (Classical.choose_spec yes)]
  refine ⟨(members C).map g,?_,by rw [List.length_map,members_size],
    fun i ci => List.mem_map.mpr ⟨f i,(mem_members _ _).mpr ci,rule (.inl i)⟩⟩
  intro e
  have ne : f (G.left e) ≠ f (G.right e) := by
    intro eq
    exact G.ne e (Sum.inl.inj (inj (a₁:=.inl (G.left e)) (a₂:=.inl (G.right e)) eq))
  have found := cov _ _ ne ((choose_iff _ _).mpr ⟨e,rfl⟩)
  have get (u : V ⊕ E) (hu : C (label G f u)) :
      endpoint G u ∈ (members C).map g :=
    List.mem_map.mpr ⟨_,(mem_members _ _).mpr hu,rule u⟩
  rcases found with l|r|other
  · exact .inl (get (.inl (G.left e)) l)
  · exact .inr (get (.inl (G.right e)) r)
  exact .inl (get (.inr e) other)

theorem minimum (inj : Function.Injective (label G f)) (min : Cone.Minimum G t) :
    Least (code G f) t := by
  have bound (C) (c : SetCover (code G f) C) : t ≤ size C := by
    obtain ⟨L,l,eq,_⟩ := from_line inj c
    rw [←eq]
    exact min.2 _ l
  obtain ⟨L,hL,len⟩ := min.1
  let C := fun i => i ∈ L.map f
  have up : size C ≤ t := by
    have sub : members C ⊆ L.map f := fun {_} h => (mem_members _ _).mp h
    have le := List.Nodup.length_le_of_subset (members_nodup _) sub
    rwa [members_size,List.length_map,len] at le
  exact ⟨⟨C,to_line hL f,Nat.le_antisymm up (bound _ (to_line hL f))⟩,bound⟩

#print axioms minimum

end Packing

end
end Triples
