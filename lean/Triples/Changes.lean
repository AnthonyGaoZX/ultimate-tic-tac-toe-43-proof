import Triples.Choice

namespace Triples
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000

namespace Packing

open Quasigroup Quasigroup.Space
variable {X V E : Type} [Quasigroup.Space X]
variable {G : Cone.Graph V E} {f : V → X}

def switches (G : Cone.Graph V E) (f : V → X) (x : X) :=
  G.edges.filter fun e => decide (block (f (G.left e)) (f (G.right e)) x)

/-- Each base point belongs to at most three switched lines.
The four lifted triples over a base line use both copies twice. -/
theorem local_bound (deg : Cone.subcubic G) (inj : Function.Injective (label G f))
    (x : X) : (switches G f x).length ≤ 3 := by
  have decode (p : V ⊕ E) (e : E)
      (h : block (f (G.left e)) (f (G.right e)) (label G f p)) :
      p=.inl (G.left e) ∨ p=.inl (G.right e) ∨ p=.inr e := by
    rcases h with l|r|other
    · exact .inl (inj l)
    · exact .inr (.inl (inj r))
    exact .inr (.inr (inj other))
  by_cases used : footprint G f x
  · obtain ⟨p,rfl⟩ := used
    cases p with
    | inl v =>
      refine Nat.le_trans ?_ (deg v)
      apply (List.filter_sublist.nodup G.nodupE).length_le_of_subset
      intro e h
      obtain ⟨mem,ok⟩ := List.mem_filter.mp h
      have hit := decode (.inl v) e (of_decide_eq_true ok)
      refine List.mem_filter.mpr ⟨mem,decide_eq_true ?_⟩
      simpa using hit
    | inr e =>
      refine Nat.le_trans ?_ (by decide : 1 ≤ 3)
      apply Cone.count_one G.nodupE _ e
      intro d hd
      have hit := decode (.inr e) d (of_decide_eq_true hd)
      simpa [eq_comm] using hit
  have none : switches G f x = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro e _ h
    exact used (on_edge (e:=e) (of_decide_eq_true h))
  simp [none]

#print axioms local_bound

end Packing

end
end Triples
