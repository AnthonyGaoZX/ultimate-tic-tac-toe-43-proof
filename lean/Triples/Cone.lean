import Triples.Range

namespace Triples
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000

namespace Cone

/- A simple graph, given by two enumerations and the endpoints of
each edge. `apart` holds when the graph contains a triangle. -/
structure Graph (V E : Type) where
  vertices : List V
  edges : List E
  nodupV : vertices.Nodup
  nodupE : edges.Nodup
  memV : ∀ x, x∈vertices
  memE : ∀ e, e∈edges
  three : 3 ≤ vertices.length
  left : E → V
  right : E → V
  ne : ∀ e, left e ≠ right e
  simple : ∀ e f,
    (left e = left f ∧ right e = right f) ∨
    (left e = right f ∧ right e = left f) → e=f
  apart : ∀ x, ∃ e, x≠left e ∧ x≠right e

inductive Point {V E : Type} (G : Graph V E) where
  | hub : Point G
  | node : V ⊕ E → Point G
  | leaf : V ⊕ E → Point G
open Point

variable {V E : Type} {G : Graph V E}

theorem map_nd {X Y : Type} {l : List X} (nd : l.Nodup) {f : X → Y}
    (inj : Function.Injective f) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons i t ih =>
    obtain ⟨ni,nt⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih nt⟩
    intro h
    obtain ⟨j,hj,eq⟩ := List.mem_map.mp h
    exact ni ((inj eq) ▸ hj)

def entries (G : Graph V E) : List (V ⊕ E) :=
  G.vertices.map Sum.inl ++ G.edges.map Sum.inr

theorem entries_all (G : Graph V E) (x : V ⊕ E) : x∈entries G := by
  cases x with
  | inl y => exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨y,G.memV y,rfl⟩))
  | inr e => exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨e,G.memE e,rfl⟩))

theorem entries_nd (G : Graph V E) : (entries G).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨map_nd G.nodupV (by intro i j h; cases h; rfl),
    map_nd G.nodupE (by intro i j h; cases h; rfl),?_⟩
  intro x hx y hy
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
  exact fun z => nomatch z

def enumerate (G : Graph V E) : List (Point G) :=
  hub :: ((entries G).map node ++ (entries G).map leaf)

theorem enumerate_nd (G : Graph V E) : (enumerate G).Nodup := by
  rw [enumerate,List.nodup_cons,List.nodup_append]
  refine ⟨?_,map_nd (entries_nd G) (by intro i j h; cases h; rfl),
    map_nd (entries_nd G) (by intro i j h; cases h; rfl),?_⟩
  · simp
  intro x hx y hy
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
  exact fun z => nomatch z

theorem enumerate_all (x : Point G) : x ∈ enumerate G := by
  cases x <;> simp [enumerate,entries_all]

def spoke (G : Graph V E) (u : V ⊕ E) : Triple (Point G) := (hub,node u,leaf u)
def edgeLine (G : Graph V E) (e : E) : Triple (Point G) :=
  (node (.inl (G.left e)),node (.inl (G.right e)),node (.inr e))

def blocks (G : Graph V E) : List (Triple (Point G)) :=
  (entries G).map (spoke G) ++ G.edges.map (edgeLine G)

theorem block_cases {l : Triple (Point G)} :
    l∈blocks G ↔ (∃ u, l=spoke G u) ∨ (∃ e, l=edgeLine G e) := by
  simp [blocks,G.memE,entries_all,eq_comm]

theorem distinct {l : Triple (Point G)} (hl : l∈blocks G) :
    different l.1 l.2.1 l.2.2 := by
  rcases block_cases.mp hl with ⟨u,rfl⟩|⟨e,rfl⟩
  · simp [spoke,different]
  simp [edgeLine,different,G.ne]

theorem touch_spoke (x : Point G) (u : V ⊕ E) :
    touches (spoke G u) x ↔ x=hub ∨ x=node u ∨ x=leaf u := Iff.rfl

theorem touch_edge (x : Point G) (e : E) : touches (edgeLine G e) x ↔
    x=node (.inl (G.left e)) ∨ x=node (.inl (G.right e)) ∨ x=node (.inr e) := Iff.rfl

theorem unique {l m : Triple (Point G)} (hl : l∈blocks G) (hm : m∈blocks G)
    {x y : Point G} (xy : x≠y) (lx : touches l x) (mx : touches m x)
    (ly : touches l y) (my : touches m y) : l=m := by
  rcases block_cases.mp hl with ⟨u,rfl⟩|⟨e,rfl⟩ <;>
    rcases block_cases.mp hm with ⟨v,rfl⟩|⟨f,rfl⟩ <;>
    simp only [touch_spoke,touch_edge] at lx mx ly my
  · grind
  · grind
  · grind
  apply congrArg (edgeLine G)
  have close := G.simple e f
  grind

def order (G : Graph V E) := 2*(G.vertices.length+G.edges.length)+1

instance table (G : Graph V E) : Table (Point G) where
  points := enumerate G
  nodup := enumerate_nd _
  mem := enumerate_all
  extra := order G - 7
  order := by
    simp [enumerate,entries,order]
    have := G.three
    omega
  lines := blocks G
  three := fun _ => distinct
  unique := fun _ h _ k _ _ => unique h k

theorem points_len (G : Graph V E) :
    (Table.points (V:=Point G)).length = order G := by
  change (enumerate G).length = _
  simp [order,enumerate,entries]
  omega

end Cone

end
end Triples
