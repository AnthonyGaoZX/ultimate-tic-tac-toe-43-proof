import Triples.Quasigroup
import Triples.Vectors

namespace Triples
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000

namespace Binary

open Quasigroup Quasigroup.Space
abbrev Vector (k : Nat) := Fin (k+3) → Bool
def zero (k : Nat) : Vector k := fun _ => false
abbrev Point (k : Nat) := {x : Vector k // x≠zero k}
variable {k : Nat}

def alphabet : List Bool := [false,true]
def add (x y : Vector k) : Vector k := fun i => Bool.xor (x i) (y i)

theorem add_comm (x y : Vector k) : add x y = add y x := by
  funext i
  exact (show ∀ a b, Bool.xor a b = Bool.xor b a by decide) _ _

theorem add_inv (x y : Vector k) : add x (add x y) = y := by
  funext i
  exact (show ∀ a b, Bool.xor a (Bool.xor a b) = b by decide) _ _

theorem nonzero {x y : Point k} (h : x≠y) : add x.val y.val ≠ zero k := by
  intro eq
  apply h
  apply Subtype.ext
  funext i
  exact (show ∀ a b, Bool.xor a b=false → a=b by decide) _ _ (congrFun eq i)

def third (x y : Point k) : Point k :=
  if h : x=y then x else ⟨add x.val y.val,nonzero h⟩

theorem distinct {x y : Point k} (ne : x≠y) : x≠third x y := by
  intro eq
  apply y.property
  rw [third,dite_eq_right ne] at eq
  funext i
  exact (show ∀ a b, a=Bool.xor a b → b=false by decide) _ _
    (congrFun (congrArg Subtype.val eq) i)

theorem reverse (x y : Point k) : third x (third x y) = y := by
  by_cases eq : x=y
  · subst y
    simp [third]
  rw [third,dite_eq_right (distinct eq)]
  apply Subtype.ext
  change add x.val (third x y).val = y.val
  rw [third,dite_eq_right eq]
  exact add_inv _ _

theorem commutes (x y : Point k) : third x y = third y x := by
  by_cases eq : x=y
  · rw [eq]
  rw [third,third,dite_eq_right eq,dite_eq_right (Ne.symm eq)]
  exact Subtype.ext (add_comm _ _)

scoped instance space (k : Nat) : Quasigroup.Space (Point k) where
  points := Vectors.puncture (Vectors.tuples alphabet (k+3))
    (Vectors.nodup (by decide) _) (zero k)
  nodup := Vectors.puncture_nd _ _
  mem := Vectors.puncture_mem _ _ (Vectors.covers (by decide))
  order := by
    rw [Vectors.puncture_length _ _ (Vectors.covers (by decide) _),Vectors.length]
    change 7 ≤ 2^(k+3)-1
    have : 2^3 ≤ 2^(k+3) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  op := third
  idem := fun x => by simp [third]
  comm := commutes
  inv := reverse

theorem count (k : Nat) : (Table.points (V:=Point k)).length = 2^(k+3)-1 := by
  change (Vectors.puncture (Vectors.tuples alphabet (k+3))
    (Vectors.nodup (by decide) _) (zero k)).length = _
  rw [Vectors.puncture_length _ _ (Vectors.covers (by decide) _),Vectors.length]
  rfl

theorem lines {x y z : Point k} :
    through x y z ↔ x≠y ∧ add x.val y.val=z.val := by
  rw [through_iff]
  apply and_congr_right
  intro ne
  change third x y=z ↔ _
  rw [third,dite_eq_right ne]
  exact ⟨congrArg Subtype.val,fun h => Subtype.ext h⟩

def half (x : Point k) := x.val 0=true
def one (k : Nat) : Point k := ⟨fun _ => true, by
  intro eq
  exact Bool.noConfusion (congrFun eq 0)⟩

theorem cap : noLine (half (k:=k)) := by
  apply cap_iff.mpr
  intro x y ne hx hy
  change half (third x y) → False
  rw [third,dite_eq_right ne]
  change Bool.xor (x.val 0) (y.val 0)=true → False
  unfold half at hx hy
  rw [hx,hy]
  decide

theorem half_bound : 2^(k+3) ≤ 2 * size (half (k:=k)) := by
  let e := one k
  let S := half (k:=k)
  have se : S e := rfl
  let A := fun x => ¬S x
  let B := fun x => S x ∧ x≠e
  have im (x) (hx : A x) : B (op e x) := by
    have ne : e≠x := fun eq => hx (eq ▸ se)
    refine ⟨?_,(distinct ne).symm⟩
    change half (third e x)
    rw [third,dite_eq_right ne]
    change Bool.xor true (x.val 0)=true
    exact (show ∀ b, b≠true → Bool.xor true b=true by decide) _ hx
  have inj : size A ≤ size B := inject_size (op e) im
    (fun _ _ _ _ eq => left_cancel eq)
  have db : size B + 1 = size S := drop_eq se
  have ab : size S + size A = Table.extra (Point k)+4+3 := complement S
  have n := count k
  rw [Table.order] at n
  change _ ≤ 2 * size S
  omega

theorem maximum {m : Nat} (I : Independence (Point k) m) : 2*m = 2^(k+3) := by
  have lower := half_bound (k:=k)
  have le := I.2 _ cap
  have n := count k
  rw [Table.order] at n
  have upper := I.bound sts
  omega

/-- Exact time and all optimal openings of the binary projective
spaces on the nonzero vectors in dimension k + 3. -/
theorem projective_time (k : Nat) :
    Exact (Point k) (5*(2^(k+3)-1)-4) ∧
    ∀ pair : Point k × Point k, first (5*(2^(k+3)-1)-4) pair ↔ pair.1=pair.2 := by
  obtain ⟨m,I⟩ := independence_exists (Sq:=Point k)
  have n := count k
  rw [Table.order] at n
  have high := maximum I
  have eq : threshold (Point k) m = m-1 := by
    rw [threshold,count,Nat.min_def]
    split <;> omega
  have time : deadline (Point k) (threshold (Point k) m) = 5*(2^(k+3)-1)-4 := by
    rw [deadline,count,eq]
    omega
  have split : AllSplit (Point k) (threshold (Point k) m) := eq.symm ▸ I.almost
  have defn := split_lower (I.uncovered (by omega)) split
  have lim := Nat.le_of_lt (threshold_le (Sq:=Point k) m)
  have exactTime := criterion (all_attacks sts I (one k)) defn (by rw [Table.order]; omega)
  rw [← time]
  refine ⟨exactTime.1,?_⟩
  rintro ⟨x,y⟩
  constructor
  · exact fun hx => (exactTime.2.2 _ hx).1
  intro h
  change x=y at h
  subst y
  exact attains (all_attacks sts I x) lim

#print axioms projective_time

end Binary

end
end Triples
