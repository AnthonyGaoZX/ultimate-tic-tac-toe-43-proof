import Triples.Encode
import Triples.PlaneBound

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

open Twist Twist.Point
open scoped Ternary

abbrev Board (G : Cone.Graph V E) (f : V → X) := Point (code G f)

/-- The realised system is complete. The same point is an optimal
opening for all inputs, independently of the size of a vertex cover. -/
theorem realised (sp : Sparse X) (room : 16 * (order G + 1) ≤ q)
    {f : V → X} (inj : Function.Injective (label G f)) {t : Nat}
    (min : Cone.Minimum G t) :
    Independence (Board G f) (q+1-t) ∧
    Exact (Board G f) (10*q+1-2*t) ∧
    first (10*q+1-2*t) ((star : Board G f),star) := by
  have := foot_size G f
  exact reduction sp (supported G f) (by omega) (minimum inj min)

/-- A ternary affine space large enough to accommodate all
labels, with order still linear in the size of the graph. -/
theorem scale (m : Nat) : ∃ k, m+9 ≤ 3^(k+2) ∧ 3^(k+2) < 3*(m+9) := by
  induction m with
  | zero => exact ⟨0,by decide,by decide⟩
  | succ m ih =>
    obtain ⟨k,lo,hi⟩ := ih
    by_cases larger : m+1+9 ≤ 3^(k+2)
    · exact ⟨k,larger,by omega⟩
    have eq : 3^(k+1+2)=3^(k+2)*3 := Nat.pow_succ 3 (k+2)
    exact ⟨k+1,by omega,by omega⟩

/-- Numeric part of both hardness reductions. For a graph of maximum
degree at most three we choose a ternary affine space and assign point
labels to vertices and edges before knowing any minimum cover. The
switched binary extension has fewer than 96(s+1) points, with s the
number of vertices plus edges. -/
theorem complete_system (deg : Cone.subcubic G) :
    ∃ (k : Nat) (f : V → Ternary.Point k),
      Function.Injective (label G f) ∧
      Steiner (Board G f) ∧
      (Table.points (V:=Board G f)).length = 2*3^(k+2)+1 ∧
      (Table.points (V:=Board G f)).length < 96*(order G+1) ∧
      ∀ t, Cone.Minimum G t →
        Independence (Board G f) (3^(k+2)+1-t) ∧
        Exact (Board G f) (10*3^(k+2)+1-2*t) ∧
        first (10*3^(k+2)+1-2*t) ((star : Board G f),star) := by
  obtain ⟨k,lo,hi⟩ := scale (16*order G+7)
  have card := Ternary.count k
  have width : 16*(order G+1) ≤ (Table.points (V:=Ternary.Point k)).length := by omega
  obtain ⟨f,inj⟩ := greedy (X:=Ternary.Point k) deg (by omega)
  have count := Twist.count (code G f)
  rw [card] at count
  refine ⟨k,f,inj,sts,count,?_,?_⟩
  · rw [count]
    omega
  intro t min
  have sp : Sparse (Ternary.Point k) := by
    intro T ok
    rw [card]
    exact Ternary.secant_bound ok
  have exactGame := realised sp width inj min
  rw [card] at exactGame
  exact exactGame

#print axioms complete_system

end Packing

end
end Triples
