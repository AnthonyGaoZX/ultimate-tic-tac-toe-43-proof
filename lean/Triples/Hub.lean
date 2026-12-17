import Triples.Cone

namespace Triples
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000

namespace Cone
open Point
variable {V E : Type} {G : Graph V E}

theorem far (G : Graph V E) (u v : V ⊕ E) : ∃ w, w≠u ∧ w≠v := by
  apply Classical.byContradiction
  intro no
  have sub : entries G ⊆ [u,v] := by
    intro x _
    simp
    by_cases eq : x=u
    · exact .inl eq
    exact .inr (Classical.byContradiction fun ne => no ⟨x,eq,ne⟩)
  have len := (entries_nd G).length_le_of_subset sub
  simp [entries] at len
  have := G.three
  omega

theorem vertex (G : Graph V E) : ∃ x, x ∈ G.vertices := by
  have h := G.three
  cases g : G.vertices with
  | nil => simp [g] at h
  | cons v t => exact ⟨v,by simp⟩

theorem centre (G : Graph V E) : Universal (hub : Point G) := by
  intro v ne
  cases v with
  | hub => exact (ne rfl).elim
  | node u =>
    exact ⟨leaf u,ne,by simp,by simp,spoke G u,block_cases.mpr (.inl ⟨u,rfl⟩),
      .inl rfl,.inr (.inl rfl),.inr (.inr rfl)⟩
  | leaf u =>
    exact ⟨node u,ne,by simp,by simp,spoke G u,block_cases.mpr (.inl ⟨u,rfl⟩),
      .inl rfl,.inr (.inr rfl),.inr (.inl rfl)⟩

theorem restrict {p : Point G} (np : p≠hub) : ∃ u, p=node u ∨ p=leaf u := by
  cases p with
  | hub => exact (np rfl).elim
  | node u => exact ⟨u,.inl rfl⟩
  | leaf u => exact ⟨u,.inr rfl⟩

theorem only {p : Point G} (full : Universal p) : p=hub := by
  apply Classical.byContradiction
  intro np
  obtain ⟨u,spot⟩ := restrict np
  obtain ⟨w,ne,_⟩ := far G u u
  obtain ⟨d,_,_,_,l,hl,hp,hw,_⟩ := full (leaf w) (by grind)
  rcases block_cases.mp hl with ⟨x,rfl⟩|⟨e,rfl⟩
  · simp only [touch_spoke] at hp hw
    grind
  simp [touch_edge] at hw

theorem avoid_one (p : Point G) : ∃ e, ¬touches (edgeLine G e) p := by
  obtain ⟨v,_⟩ := vertex G
  obtain ⟨t,_,_⟩ := G.apart v
  cases p with
  | hub => exact ⟨t,by simp [touch_edge]⟩
  | leaf => exact ⟨t,by simp [touch_edge]⟩
  | node x =>
    cases x with
    | inl y =>
      obtain ⟨e,a,b⟩ := G.apart y
      exact ⟨e,by simp [touch_edge,a,b]⟩
    | inr f =>
      obtain ⟨e,a,_⟩ := G.apart (G.left f)
      have ne : f≠e := fun eq => a (congrArg G.left eq)
      exact ⟨e,by simp [touch_edge,ne]⟩

theorem uncovered (G : Graph V E) : Uncovered (Point G) := by
  intro p q _
  have some (l : Triple (Point G)) (hl : l∈blocks G) (a : ¬touches l p) (b : ¬touches l q) :
      HitLine (others p q) :=
    ⟨l,hl,fun i hi => ⟨fun h => a (h ▸ hi),fun h => b (h ▸ hi)⟩⟩
  by_cases ph : p=hub
  · obtain ⟨e,miss⟩ := avoid_one q
    exact some (edgeLine G e) (block_cases.mpr (.inr ⟨_,rfl⟩)) (by simp [ph,touch_edge]) miss
  by_cases qh : q=hub
  · obtain ⟨e,miss⟩ := avoid_one p
    exact some (edgeLine G e) (block_cases.mpr (.inr ⟨_,rfl⟩)) miss (by simp [qh,touch_edge])
  obtain ⟨u,s⟩ := restrict ph
  obtain ⟨v,t⟩ := restrict qh
  obtain ⟨w,x,y⟩ := far G u v
  apply some (spoke G w) (block_cases.mpr (.inl ⟨w,rfl⟩)) <;>
    rw [touch_spoke] <;> grind

end Cone

end
end Triples
