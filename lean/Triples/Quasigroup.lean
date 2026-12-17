import Triples.Design
import Triples.Range

namespace Triples
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000

namespace Quasigroup

/- A finite Steiner quasigroup, with the three laws stating
idempotence, commutativity and the involution of each row. -/
class Space (V : Type) where
  points : List V
  nodup : points.Nodup
  mem : ∀ p, p ∈ points
  order : 7 ≤ points.length
  op : V → V → V
  idem : ∀ x, op x x = x
  comm : ∀ x y, op x y = op y x
  inv : ∀ x y, op x (op x y) = y

variable {V : Type} [Space V]
open Space

theorem left_cancel {x y z : V} (h : op x y = op x z) : y=z := by
  have t := congrArg (op x) h
  rwa [inv,inv] at t

theorem distinct {x y : V} (h : x≠y) : different x y (op x y) := by
  refine ⟨h,?_,?_⟩
  · intro eq
    exact h (left_cancel ((idem x).trans eq))
  · intro eq
    exact h.symm (left_cancel ((idem y).trans (eq.trans (comm x y))))

def block (x y : V) : SetV V := trio x y (op x y)

theorem reorder {x y a b : V} (h : a ≠ b)
    (ha : block x y a) (hb : block x y b) : block x y = block a b := by
  have h₁ := comm x y
  have h₂ := inv x y
  have h₃ : op y (op x y) = x := by rw [comm x y,inv]
  have h₄ := comm x (op x y)
  have h₅ := comm y (op x y)
  funext i
  apply propext
  unfold block trio at *
  grind

/-- Use one orientation for an unordered line, independently of
which pair generated it. -/
def describes (S : SetV V) (r : Triple V) :=
  different r.1 r.2.1 r.2.2 ∧ ∀ i, touches r i ↔ S i

def rep (S : SetV V) : Triple V :=
  if h : ∃ r, describes S r then Classical.choose h
  else
    let v := (points (V:=V))[0]'(by have := order (V:=V); omega)
    (v,v,v)

theorem rep_spec {x y : V} (h : x≠y) : describes (block x y) (rep (block x y)) := by
  have ex : ∃ r, describes (block x y) r := ⟨(x,y,op x y),distinct h,fun _ => Iff.rfl⟩
  unfold rep
  rw [dite_eq_left ex]
  exact Classical.choose_spec ex

def listLines (V : Type) [Space V] : List (Triple V) :=
  ((points (V:=V)).flatMap fun x =>
     ((points (V:=V)).filter (fun y => decide (x ≠ y))).map
        (fun y => rep (block x y))).eraseDups

theorem available {x y : V} (h : x≠y) : rep (block x y) ∈ listLines V := by
  rw [listLines,List.mem_eraseDups]
  exact List.mem_flatMap.mpr ⟨x,mem x,List.mem_map.mpr
    ⟨y,List.mem_filter.mpr ⟨mem y,decide_eq_true h⟩,rfl⟩⟩

theorem generated {l : Triple V} (hl : l ∈ listLines V) :
    ∃ x y, x≠y ∧ l=rep (block x y) := by
  rw [listLines,List.mem_eraseDups] at hl
  obtain ⟨x,_,q⟩ := List.mem_flatMap.mp hl
  obtain ⟨y,h,eq⟩ := List.mem_map.mp q
  exact ⟨x,y,of_decide_eq_true (List.mem_filter.mp h).2,eq.symm⟩

theorem identify {l : Triple V} (hl : l ∈ listLines V) {x y : V} (h : x≠y)
    (hx : touches l x) (hy : touches l y) : l = rep (block x y) := by
  obtain ⟨a,b,ab,rfl⟩ := generated hl
  have sp := (rep_spec ab).2
  exact congrArg rep (reorder h ((sp x).mp hx) ((sp y).mp hy))

scoped instance toTable : Table V where
  points := points
  nodup := nodup
  mem := mem
  extra := (points (V:=V)).length - 7
  order := by have := order (V:=V); omega
  lines := listLines V
  three := by
    intro l hl
    obtain ⟨a,b,ab,rfl⟩ := generated hl
    exact (rep_spec ab).1
  unique := by
    intro l hl r hr x y ne lx rx ly ry
    exact (identify hl ne lx ly).trans (identify hr ne rx ry).symm

theorem through_iff {x y z : V} : through x y z ↔ x≠y ∧ op x y=z := by
  constructor
  · rintro ⟨ne,zx,zy,l,hl,lx,ly,lz⟩
    rw [identify hl ne lx ly] at lz
    have q := ((rep_spec ne).2 z).mp lz
    exact ⟨ne,((q.resolve_left zx).resolve_left zy).symm⟩
  rintro ⟨h,rfl⟩
  obtain ⟨_,u,v⟩ := distinct h
  have sp := (rep_spec h).2
  exact ⟨h,u.symm,v.symm,_,available h,(sp x).mpr (.inl rfl),
    (sp y).mpr (.inr (.inl rfl)),(sp _).mpr (.inr (.inr rfl))⟩

theorem sts : Steiner V := fun _ _ h => ⟨_,through_iff.mpr ⟨h,rfl⟩⟩

def Cap (S : SetV V) := ∀ x y, x≠y → S x → S y → ¬S (op x y)

theorem cap_iff {S : SetV V} : noLine S ↔ Cap S := by
  constructor
  · intro ok x y h sx sy sz
    apply ok _ (available h)
    intro i hi
    rcases ((rep_spec h).2 i).mp hi with rfl|rfl|rfl
    · exact sx
    · exact sy
    · exact sz
  intro ok l hl sub
  obtain ⟨a,b,h,rfl⟩ := generated hl
  have sp := (rep_spec h).2
  exact ok a b h (sub a ((sp a).mpr (.inl rfl)))
    (sub b ((sp b).mpr (.inr (.inl rfl)))) (sub _ ((sp _).mpr (.inr (.inr rfl))))

end Quasigroup

end
end Triples
