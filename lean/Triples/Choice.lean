import Triples.Thresholds

namespace Triples
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000

namespace Packing

open Quasigroup Quasigroup.Space Twist Twist.Point
variable {X V E : Type} [Quasigroup.Space X]
variable {G : Cone.Graph V E} {f : V → X} {t : Nat}
local notation "q" => (List.length (Table.points (V:=X)))

def Taken (G : Cone.Graph V E) (t : Nat) (v : V) :=
  ∃ C, Cone.Covers G C ∧ C.length=t ∧ v ∈ C

abbrev query (G : Cone.Graph V E) (f : V → X) (v : V) : Board G f :=
  high (code G f) (f v)

/-- A vertex label can be omitted by a maximum independent set
precisely when the vertex belongs to some minimum vertex cover. -/
theorem omission (sp : Sparse X) (room : 16 * (order G + 1) ≤ q)
    (inj : Function.Injective (label G f)) (min : Cone.Minimum G t) (v : V) :
    (∃ S : SetV (Board G f), noLine S ∧ q+1-t ≤ size S ∧ ¬S (query G f v)) ↔
    Taken G t v := by
  constructor
  · rintro ⟨S,ok,big,out⟩
    have := foot_size G f
    obtain ⟨cover,eq,_⟩ := large_form ok sp (supported G f) (by omega)
      (minimum inj min) big
    obtain ⟨C,cov,len,inc⟩ := from_line inj cover
    exact ⟨C,cov,len.trans eq,inc v out⟩
  rintro ⟨C,cov,len,mem⟩
  let B := fun i => i ∈ C.map f
  have sizeB : size B ≤ t := by
    have sub : members B ⊆ C.map f := fun {_} h => (mem_members _ _).mp h
    have le := List.Nodup.length_le_of_subset (members_nodup _) sub
    rwa [members_size,List.length_map,len] at le
  refine ⟨retain (code G f) B,keep (to_line cov f),?_,?_⟩
  · have := side_count (code G f) B
    omega
  intro h
  exact h.2 (List.mem_map.mpr ⟨v,mem,rfl⟩)

/-- When an upper point is omitted, its paired low point is
also missing and the apex is retained. This forces a split,
without imposing a parity condition on the cover size. -/
theorem split_choice (sp : Sparse X) (room : 16 * (order G + 1) ≤ q)
    (inj : Function.Injective (label G f)) (min : Cone.Minimum G t) (v : V) :
    SplitsAt (query G f v) (q+1-t) ↔ Taken G t v := by
  rw [←omission sp room inj min v]
  constructor
  · rintro ⟨b,d,_,T,ok,_,big,ind⟩
    exact ⟨T,ind,big,fun yes => (ok _ yes).1 rfl⟩
  rintro ⟨T,ind,big,out⟩
  have := foot_size G f
  obtain ⟨_,_,eq⟩ := large_form ind sp (supported G f) (by omega)
    (minimum inj min) big
  let b := low (code G f) (f v)
  have L : through (query G f v) b star := by
    rw [through_iff]
    change query G f v ≠ b ∧ Twist.complete (code G f) _ _ = star
    simp [query,b,high,low,Twist.complete]
  have missing : ¬T b := by rw [eq]; simp [b,low,retain]
  have inside : T star := by rw [eq]; trivial
  exact ⟨b,star,L,T,fun i hi => ⟨fun e => out (e ▸ hi),fun e => missing (e ▸ hi)⟩,
    inside,big,ind⟩

#print axioms omission
#print axioms split_choice

/-- For the queried vertex the delay is either zero or two plies.
A single yes/no question about minimum vertex covers decides which. -/
theorem delay (sp : Sparse X) (room : 16 * (order G + 1) ≤ q)
    (inj : Function.Injective (label G f)) (min : Cone.Minimum G t)
    (v : V) (h : Nat) :
    first h (query G f v,query G f v) ↔
      10*q+1-2*t + (if Taken G t v then 2 else 0) ≤ h := by
  have I := (realised sp room inj min).1
  have orderBound := count (code G f)
  have orderEq := Table.order (V:=Board G f)
  have width := min.2 G.vertices (fun e => .inl (G.memV (G.left e)))
  have little : t ≤ q := by unfold order at room; omega
  change (Table.points (V:=Board G f)).length = _ at orderBound
  have linesOpen := I.uncovered (by omega)
  rw [fixed_double I linesOpen (sts _) h,deadline,localIndex,split_choice sp room inj min v]
  split <;> omega

/-- One reduction instance, simultaneously for all graph vertices.
Every queried double can be identified without a supplied cover.
The star double always attains the optimum. -/
theorem compare (sp : Sparse X) (room : 16 * (order G + 1) ≤ q)
    (inj : Function.Injective (label G f)) (min : Cone.Minimum G t) :
    Steiner (Board G f) ∧ Exact (Board G f) (10*q+1-2*t) ∧
    first (10*q+1-2*t) ((star : Board G f),star) ∧
    ∀ v, (first (10*q+1-2*t) (query G f v,query G f v) ↔ ¬Taken G t v) ∧
      (Taken G t v ↔ ∃ S : SetV (Board G f),
        noLine S ∧ size S=q+1-t ∧ ¬S (query G f v)) := by
  obtain ⟨I,exactT,wins⟩ := realised sp room inj min
  refine ⟨sts,exactT,wins,fun v => ⟨?_,?_⟩⟩
  · rw [delay sp room inj min v]
    by_cases yes : Taken G t v <;> simp [yes]
  rw [←omission sp room inj min v]
  constructor
  · rintro ⟨S,ok,lo,miss⟩
    exact ⟨S,ok,Nat.le_antisymm (I.2 S ok) lo,miss⟩
  rintro ⟨S,ok,val,miss⟩
  exact ⟨S,ok,Nat.le_of_eq val.symm,miss⟩

#print axioms delay
#print axioms compare

open scoped Ternary

/-- The same injective encoding works independently of the value of t. -/
theorem recognition (deg : Cone.subcubic G) :
    ∃ (k : Nat) (f : V → Ternary.Point k),
      Function.Injective (label G f) ∧ Steiner (Board G f) ∧
      (Table.points (V:=Board G f)).length < 96*(order G+1) ∧
      ∀ t, Cone.Minimum G t →
        Exact (Board G f) (10*3^(k+2)+1-2*t) ∧
        first (10*3^(k+2)+1-2*t) ((star : Board G f),star) ∧
        ∀ v, (first (10*3^(k+2)+1-2*t) (query G f v,query G f v) ↔ ¬Taken G t v) ∧
          (∀ h, first h (query G f v,query G f v) ↔
            10*3^(k+2)+1-2*t+(if Taken G t v then 2 else 0) ≤ h) := by
  obtain ⟨k,lo,hi⟩ := scale (16*order G+7)
  have card := Ternary.count k
  have width : 16*(order G+1) ≤ (Table.points (V:=Ternary.Point k)).length := by omega
  obtain ⟨f,inj⟩ := greedy (X:=Ternary.Point k) deg (by omega)
  have countB := Twist.count (code G f)
  have sp : Sparse (Ternary.Point k) := by
    intro T ok
    rw [card]
    exact Ternary.secant_bound ok
  refine ⟨k,f,inj,sts,?_,?_⟩
  · rw [countB]
    omega
  intro t min
  rw [←card]
  obtain ⟨_,time,starWins,answer⟩ := compare sp width inj min
  exact ⟨time,starWins,fun v => ⟨(answer v).1,delay sp width inj min v⟩⟩

#print axioms recognition

end Packing

end
end Triples
