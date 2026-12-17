import Triples.VertexCover

namespace Triples
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000

/-- Number of lines containing the point, for a list with no repetitions. -/
def valency {V : Type} [Table V] (p : V) :=
  ((Table.lines (V:=V)).filter (fun l => decide (touches l p))).length

namespace Cone
open Point
variable {V E : Type} {G : Graph V E}

def subcubic (G : Graph V E) :=
  ∀ x : V, (G.edges.filter (fun e => decide (x=G.left e ∨ x=G.right e))).length ≤ 3

theorem blocks_nd (G : Graph V E) : (Table.lines (V:=Point G)).Nodup := by
  change (blocks G).Nodup
  unfold blocks
  rw [List.nodup_append]
  refine ⟨map_nd (entries_nd G) ?_,map_nd G.nodupE ?_,?_⟩
  · intro x y h
    simpa [spoke] using h
  · intro e f h
    simp [edgeLine] at h
    exact h.2.2
  intro l hl r hr
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hl
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp hr
  simp [spoke,edgeLine]

theorem count_one {X : Type} {L : List X} (nd : L.Nodup)
    (p : X → Bool) (x : X) (only : ∀ y, p y = true → y=x) : (L.filter p).length ≤ 1 := by
  have sub : L.filter p ⊆ [x] := by
    intro y hy
    exact List.mem_singleton.mpr (only y (List.mem_filter.mp hy).2)
  exact (List.filter_sublist.nodup nd).length_le_of_subset sub

theorem degree_four (g : subcubic G) (p : Point G) (non : p≠hub) : valency p ≤ 4 := by
  let f := fun l : Triple (Point G) => decide (touches l p)
  change ((blocks G).filter f).length ≤ 4
  rw [blocks,List.filter_append,List.length_append,List.filter_map,List.filter_map,
    List.length_map,List.length_map]
  refine Nat.add_le_add (show _ ≤ 1 from ?_) (show _ ≤ 3 from ?_)
  · obtain ⟨x,h⟩ := restrict non
    apply count_one (entries_nd G) _ x
    intro y hy
    simp [f,touch_spoke] at hy
    grind
  obtain ⟨x,h⟩ := restrict non
  rcases h with rfl|rfl
  · cases x with
    | inl v =>
      have eq : (f ∘ edgeLine G) = (fun e => decide (v=G.left e ∨ v=G.right e)) := by
        funext e
        simp [f,touch_edge]
      rw [eq]
      exact g v
    | inr e =>
      apply Nat.le_trans _ (by decide : 1 ≤ 3)
      apply count_one G.nodupE _ e
      intro z h
      simpa [f,touch_edge,eq_comm] using h
  have eq : G.edges.filter (f ∘ edgeLine G) = [] := by
    apply List.filter_eq_nil_iff.mpr
    simp [f,touch_edge]
  simp [eq]

#print axioms degree_four

end Cone

end
end Triples
