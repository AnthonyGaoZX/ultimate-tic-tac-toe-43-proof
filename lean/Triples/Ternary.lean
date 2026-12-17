import Triples.Orbits
import Triples.Vectors

namespace Triples
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000

namespace Ternary

open Quasigroup Quasigroup.Space

/- The parameter k counts coordinates beyond the initial two. -/
abbrev Point (k : Nat) := Fin (k+2) → Fin 3
variable {k m : Nat}

def alphabet : List (Fin 3) := [0,1,2]
def third (x y : Fin 3) := -(x+y)

scoped instance space (k : Nat) : Quasigroup.Space (Point k) where
  points := Vectors.tuples alphabet (k+2)
  nodup := Vectors.nodup (by decide) _
  mem := Vectors.covers (by decide)
  order := by
    rw [Vectors.length]
    exact Nat.le_trans (show 7 ≤ 3^2 from by decide)
      (Nat.pow_le_pow_right (by decide) (by omega))
  op := fun x y i => third (x i) (y i)
  idem := fun x => funext fun i =>
    (show ∀ a, third a a = a by decide) (x i)
  comm := fun x y => funext fun i =>
    (show ∀ a b, third a b = third b a by decide) (x i) (y i)
  inv := fun x y => funext fun i =>
    (show ∀ a b, third a (third a b) = b by decide) (x i) (y i)

theorem count (k : Nat) : (Table.points (V:=Point k)).length = 3^(k+2) :=
  Vectors.length alphabet _

theorem lines {x y z : Point k} :
    through x y z ↔ x≠y ∧ ∀ i, x i + y i + z i = 0 := by
  rw [through_iff]
  have eq : ∀ a b c : Fin 3, third a b = c ↔ a+b+c=0 := by decide
  exact and_congr_right fun _ => ⟨fun e i => (eq _ _ _).mp (congrFun e i),
    fun e => funext fun i => (eq _ _ _).mpr (e i)⟩

def shift (x y z : Point k) : Point k := op x (op y z)

theorem automorphism (x y : Point k) : Relabel (shift x y) := by
  have inj : Function.Injective (shift x y) :=
    fun _ _ h => left_cancel (left_cancel h)
  refine ⟨inj,?_⟩
  intro u v w line
  obtain ⟨ne,rfl⟩ := through_iff.mp line
  refine through_iff.mpr ⟨fun e => ne (inj e),?_⟩
  funext i
  exact (show ∀ a b s t,
    third (third a (third b s)) (third a (third b t)) =
      third a (third b (third s t)) by decide) (x i) (y i) (u i) (v i)

theorem transitive (k : Nat) : Transitive (Point k) := by
  intro x y
  exact ⟨shift x y,automorphism x y,by rw [shift,comm y x,inv]⟩

theorem cycle (x y z : Point k) : shift x y (shift x y (shift x y z)) = z := by
  funext i
  exact (show ∀ a b c, third a (third b (third a (third b
    (third a (third b c))))) = c by decide) (x i) (y i) (z i)

theorem no_fixed {x y : Point k} (h : x≠y) (z : Point k) : shift x y z ≠ z := by
  intro eq
  have e : op x (op y z) = op y (op y z) := eq.trans (inv y z).symm
  rw [comm x,comm y (op y z)] at e
  exact h (left_cancel e)

theorem odd_count (k : Nat) : ∃ r, 3^k=2*r+1 := by
  induction k with
  | zero => exact ⟨0,by decide⟩
  | succ k ih =>
    obtain ⟨r,eq⟩ := ih
    exact ⟨3*r+1,by rw [Nat.pow_succ]; omega⟩

theorem cap_bound (I : Independence (Point k) m) : 2*m ≤ 3^(k+2)-1 := by
  have n : 3^(k+2) = Table.extra (Point k)+7 := (count k).symm.trans Table.order
  have multiple : 3^(k+2) = 3 * 3^(k+1) := by rw [Nat.pow_succ,Nat.mul_comm]
  obtain ⟨r,odd⟩ := odd_count (k+2)
  have bound := I.bound sts
  apply Classical.byContradiction
  intro contra
  obtain ⟨S,ok,len⟩ := I.1
  have large : (points (V:=Point k)).length < 2*size S := by
    change (Table.points (V:=Point k)).length < 2*size S
    rw [count]
    clear multiple
    omega
  let T := fun i => ¬S i
  have card : size S + size T = Table.extra (Point k)+4+3 := complement S
  have ex : ∃ x y, T x ∧ T y ∧ x≠y := by
    apply Classical.byContradiction
    intro no
    have one := (small_iff (S:=T)).mpr (fun x y tx ty =>
      Classical.byContradiction fun h => no ⟨x,y,tx,ty,h⟩)
    omega
  obtain ⟨x,y,hx,hy,ne⟩ := ex
  have keep (z) (hz : T z) : T (shift x y z) :=
    closed_complement ok large hx (closed_complement ok large hy hz)
  obtain ⟨q,hq⟩ := orbits _ (cycle x y) (no_fixed ne) T keep
  have eq : 3^(k+2) = 2 * size T + 1 := by clear multiple hq; omega
  rw [hq] at eq
  have imposs : ∀ p q : Nat, 3*p ≠ 2*(3*q)+1 := by omega
  exact imposs _ q (multiple.symm.trans eq)

/-- Winning time on every ternary affine space of dimension at
least two, in terms of its cap number. All doubles attain it. -/
theorem affine_time (I : Independence (Point k) m) :
    Exact (Point k) (4*3^(k+2)-3+2*m) ∧
    ∀ pair : Point k × Point k, first (4*3^(k+2)-3+2*m) pair ↔ pair.1=pair.2 := by
  have h := cap_bound I
  have th : threshold (Point k) m = m := by
    rw [threshold,count,Nat.min_def]
    split <;> omega
  have eq : deadline (Point k) (threshold (Point k) m) = 4*3^(k+2)-3+2*m := by
    rw [deadline,count,th]
  exact eq ▸ design sts (transitive k) I

#print axioms affine_time

def ProgressionFree (S : SetV (Point k)) : Prop :=
  ∀ x y z, S x → S y → S z → (∀ i, x i + y i + z i = 0) → x=y

theorem cap_iff_free {S : SetV (Point k)} : noLine S ↔ ProgressionFree S := by
  rw [cap_iff]
  constructor
  · intro ok x y z sx sy sz sum
    apply Classical.byContradiction
    intro ne
    have eq := (through_iff.mp (lines.mpr ⟨ne,sum⟩)).2
    exact ok x y ne sx sy (eq.symm ▸ sz)
  intro ok x y ne sx sy sz
  have eq := lines.mp (through_iff.mpr ⟨ne,rfl⟩)
  exact ne (ok x y _ sx sy sz eq.2)

def Largest (k m : Nat) : Prop :=
  (∃ S : SetV (Point k), ProgressionFree S ∧ size S=m) ∧
  ∀ S : SetV (Point k), ProgressionFree S → size S ≤ m

/-- The cap size exists, with the claimed winning time and no
geometric hypotheses left to check. -/
theorem cap_time (k : Nat) :
    ∃ m, Largest k m ∧ Exact (Point k) (4*3^(k+2)-3+2*m) ∧
      ∀ pair : Point k × Point k, first (4*3^(k+2)-3+2*m) pair ↔ pair.1=pair.2 := by
  obtain ⟨m,I⟩ := independence_exists (Sq:=Point k)
  refine ⟨m,?_,affine_time I⟩
  unfold Largest
  simp only [← cap_iff_free]
  exact I

#print axioms cap_time

end Ternary

end
end Triples
