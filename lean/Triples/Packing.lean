import Triples.Degree
import Triples.Support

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

open Cone

def order (G : Graph V E) := G.vertices.length+G.edges.length

def label (G : Graph V E) (f : V → X) : V ⊕ E → X
  | .inl i => f i
  | .inr e => op (f (G.left e)) (f (G.right e))

def seen (G : Graph V E) (L : List V) : V ⊕ E → Prop
  | .inl i => i ∈ L
  | .inr e => G.left e ∈ L ∧ G.right e ∈ L

def fits (G : Graph V E) (L : List V) (f : V → X) :=
  ∀ u v, seen G L u → seen G L v → label G f u=label G f v → u=v

def joins (G : Graph V E) (p r : V) (e : E) :=
  (p=G.left e ∧ r=G.right e) ∨ (p=G.right e ∧ r=G.left e)

def nearby (G : Graph V E) (p : V) : List V :=
  (G.edges.filter fun e => decide (p=G.left e ∨ p=G.right e)).map
    (fun e => if p=G.left e then G.right e else G.left e)

theorem listed {p r : V} {e : E} (j : joins G p r e) : r ∈ nearby G p := by
  refine List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨G.memE _,decide_eq_true ?_⟩,?_⟩
  · unfold joins at j
    grind
  have := G.ne e
  unfold joins at j
  grind

def safe (G : Graph V E) (p : V) (f : V → X) (z : X) :=
  (∀ u, z≠label G f u) ∧
  (∀ e r, joins G p r e → ∀ u, op (f r) z ≠ label G f u)

/-- Even if we count the current labels of future vertices and
edges as forbidden, at most four labels per entry are excluded. -/
theorem available (deg : subcubic G) (room : 4*order G < q)
    (p : V) (f : V → X) : ∃ z, safe G p f z := by
  let used := (entries G).map (label G f)
  let L := nearby G p
  let blockList := used ++ L.flatMap (fun r => used.map (op (f r)))
  have len : used.length = order G := by simp [used,entries,order]
  have few : L.length ≤ 3 := by rw [show L=nearby G p from rfl,nearby,List.length_map]; exact deg p
  have mult : (L.flatMap (fun r => used.map (op (f r)))).length = L.length*used.length := by
    rw [List.length_flatMap]
    simp only [List.length_map]
    rw [show (fun _ : V => used.length) = Function.const V used.length from rfl,
      List.map_const,List.sum_replicate_nat]
  have short : blockList.length < q := by
    have := Nat.mul_le_mul_right used.length few
    rw [show blockList=used ++ _ from rfl,List.length_append,mult]
    omega
  have ex : ∃ z : X, z ∉ blockList := by
    apply Classical.byContradiction
    intro no
    have incl : (Table.points (V:=X)) ⊆ blockList :=
      fun {z} _ => Classical.byContradiction fun h => no ⟨z,h⟩
    exact Nat.not_le.mpr short (List.Nodup.length_le_of_subset Table.nodup incl)
  obtain ⟨z,hz⟩ := ex
  have old (u) : label G f u ∈ used := List.mem_map.mpr ⟨u,entries_all _ _,rfl⟩
  refine ⟨z,fun u eq => hz (List.mem_append.mpr (.inl (eq.symm ▸ old u))),?_⟩
  intro e r j u bad
  have eq : op (f r) (label G f u) = z := by rw [←bad,inv]
  exact hz (List.mem_append.mpr (.inr (List.mem_flatMap.mpr
    ⟨r,listed j,List.mem_map.mpr ⟨_,old u,eq⟩⟩)))

variable {p : V} {f : V → X} {L : List V} {z : X}

def extend (f : V → X) (p : V) (z : X) := fun i => if i=p then z else f i

theorem cases_next (G : Graph V E) (f : V → X) (z : X) (fresh : p∉L)
    (u : V ⊕ E) (h : seen G (p::L) u) :
    (seen G L u ∧ label G (extend f p z) u = label G f u) ∨
    (u=.inl p ∧ label G (extend f p z) u = z) ∨
    ∃ e r, u=.inr e ∧ joins G p r e ∧ r∈L ∧ label G (extend f p z) u=op (f r) z := by
  cases u with
  | inl i =>
    rcases List.mem_cons.mp h with rfl|old
    · exact .inr (.inl ⟨rfl,by simp [label,extend]⟩)
    have ne : i≠p := fun e => fresh (e ▸ old)
    exact .inl ⟨old,by simp [label,extend,ne]⟩
  | inr e =>
    have ne := G.ne e
    rcases List.mem_cons.mp h.1 with left|l
    · have right : G.right e ≠ p := fun eq => ne (left.trans eq.symm)
      refine .inr (.inr ⟨e,G.right e,rfl,.inl ⟨left.symm,rfl⟩,
        (List.mem_cons.mp h.2).resolve_left right,?_⟩)
      simp [label,extend,left,right,comm z (f (G.right e))]
    rcases List.mem_cons.mp h.2 with right|r
    · have left : G.left e ≠ p := fun eq => ne (eq.trans right.symm)
      refine .inr (.inr ⟨e,G.left e,rfl,.inr ⟨right.symm,rfl⟩,l,?_⟩)
      simp [label,extend,right,left]
    have left : G.left e ≠ p := fun eq => fresh (eq ▸ l)
    have right : G.right e ≠ p := fun eq => fresh (eq ▸ r)
    exact .inl ⟨⟨l,r⟩,by simp [label,extend,left,right]⟩

theorem extend_fits (ok : fits G L f) (fresh : p∉L) (fine : safe G p f z) :
    fits G (p::L) (extend f p z) := by
  have different (r : V) : z≠op (f r) z :=
    (Quasigroup.distinct (Ne.symm (show z≠f r from fine.1 (.inl r)))).2.2
  have endpoint {e d r s} (jr : joins G p r e) (js : joins G p s d)
      (hr : r∈L) (hs : s∈L) (eq : op (f r) z=op (f s) z) : e=d := by
    rw [comm (f r),comm (f s)] at eq
    have same : r=s := Sum.inl.inj
      (ok (.inl r) (.inl s) hr hs (left_cancel eq))
    apply G.simple
    unfold joins at *
    grind
  intro u v hu hv eq
  rcases cases_next G f z fresh u hu with ⟨ou,su⟩|⟨rfl,su⟩|⟨e,r,rfl,jr,hr,su⟩ <;>
    rcases cases_next G f z fresh v hv with ⟨ov,sv⟩|⟨rfl,sv⟩|⟨d,s,rfl,js,hs,sv⟩ <;>
    simp only [su,sv] at eq
  · exact ok u v ou ov eq
  · exact False.elim (fine.1 _ eq.symm)
  · exact False.elim (fine.2 _ _ js _ eq.symm)
  · exact False.elim (fine.1 _ eq)
  · rfl
  · exact False.elim (different s eq)
  · exact False.elim (fine.2 _ _ jr _ eq)
  · exact False.elim (different r eq.symm)
  exact congrArg Sum.inr (endpoint jr js hr hs eq)

/-- A linear order bound for realising the edges as distinct
triples. The third points are mutually distinct and disjoint
from the labels of the vertices. -/
theorem greedy (deg : subcubic G) (room : 4*order G < q) :
    ∃ f : V → X, Function.Injective (label G f) := by
  have step (L : List V) (nd : L.Nodup) : ∃ f : V → X, fits G L f := by
    induction L with
    | nil =>
      obtain ⟨x,_⟩ := somePoint (Sq:=X)
      refine ⟨fun _ => x,?_⟩
      intro u v hu
      cases u <;> simp [seen] at hu
    | cons p L ih =>
      obtain ⟨fresh,nodup⟩ := List.nodup_cons.mp nd
      obtain ⟨f,hf⟩ := ih nodup
      obtain ⟨z,hz⟩ := available deg room p f
      exact ⟨_,extend_fits hf fresh hz⟩
  obtain ⟨f,ok⟩ := step G.vertices G.nodupV
  have all (u : V ⊕ E) : seen G G.vertices u := by
    cases u
    · exact G.memV _
    exact ⟨G.memV _,G.memV _⟩
  exact ⟨f,fun u v => ok u v (all u) (all v)⟩

#print axioms greedy

end Packing

end
end Triples
