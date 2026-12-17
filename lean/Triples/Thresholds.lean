import Triples.FullReduction

namespace Triples
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000

namespace Packing

open Quasigroup
variable {S : Type} [Table S]

/-- Meet every line in at least one point. -/
def Transversal (C : SetV S) :=
  ∀ l ∈ (Table.lines (V:=S)), ∃ x, touches l x ∧ C x

def CoverNumber (S : Type) [Table S] (k : Nat) :=
  (∃ C : SetV S, Transversal C ∧ size C=k) ∧
    ∀ C : SetV S, Transversal C → k ≤ size C

theorem dual {m : Nat} (ind : Independence S m) :
    CoverNumber S ((Table.points (V:=S)).length-m) := by
  rw [Table.order]
  obtain ⟨A,ok,n⟩ := ind.1
  refine ⟨⟨fun i => ¬A i,?_,?_⟩,?_⟩
  · intro l hl
    apply Classical.byContradiction
    intro no
    exact ok l hl (fun i hi => Classical.byContradiction fun missing => no ⟨i,hi,missing⟩)
  · have := complement A
    omega
  intro C hit
  have valid : noLine (fun i => ¬C i) := by
    intro l hl full
    obtain ⟨i,hi,ci⟩ := hit l hl
    exact full i hi ci
  have := ind.2 _ valid
  have := complement C
  omega

variable {V E : Type} {G : Cone.Graph V E}
open scoped Ternary Twist
open Twist.Point

/-- Include the cover and independence thresholds and the game
time for the very same explicit full system. -/
theorem three_values (deg : Cone.subcubic G) :
    ∃ (k : Nat) (f : V → Ternary.Point k),
      Function.Injective (label G f) ∧ Steiner (Board G f) ∧
      (Table.points (V:=Board G f)).length = 2*3^(k+2)+1 ∧
      3^(k+2) < 48*(order G+1) ∧
      ∀ t, Cone.Minimum G t →
        Independence (Board G f) (3^(k+2)+1-t) ∧
        CoverNumber (Board G f) (3^(k+2)+t) ∧
        Exact (Board G f) (10*3^(k+2)+1-2*t) ∧
        first (10*3^(k+2)+1-2*t) ((star : Board G f),star) := by
  obtain ⟨k,f,inj,sts,size,upper,works⟩ := complete_system deg
  refine ⟨k,f,inj,sts,size,by omega,?_⟩
  intro t min
  obtain ⟨I,exactTime,first⟩ := works t min
  have bound := min.2 G.vertices (fun e => .inl (G.memV (G.left e)))
  have codes : order G ≤ (Table.points (V:=Ternary.Point k)).length := by
    have incl : (Cone.entries G).map (label G f) ⊆ (Table.points (V:=Ternary.Point k)) :=
      fun {_} _ => Table.mem _
    have h := List.Nodup.length_le_of_subset (Cone.map_nd (Cone.entries_nd G) inj) incl
    simpa [Cone.entries,order] using h
  rw [Ternary.count] at codes
  have t_le : t ≤ 3^(k+2) := by unfold order at codes; omega
  have cover := dual I
  rw [size,show 2*3^(k+2)+1-(3^(k+2)+1-t)=3^(k+2)+t by omega] at cover
  exact ⟨I,cover,exactTime,first⟩

/- For the numerical separation lemma every quantity is multiplied
by the denominator d of the rational estimate. R=d*r is the scale
in the independent-set gap, Q=d*q the order of the base, and T=d*t
the padded graph cover number. -/
def Near (scaled estimate : Nat) : Prop :=
  999999 * scaled ≤ 1000000 * estimate ∧ 1000000 * estimate ≤ 1000001 * scaled

def Small (R d T : Nat) := 4*T ≤ 577*R+8*d
def Large (R d T : Nat) := 579*R+8*d ≤ 4*T

theorem distinguish {d R Q T : Nat} (pos : 0<d) (scale : d ≤ R) (base : Q < 34416*R)
    (bound : T ≤ Q) (gap : Small R d T ∨ Large R d T) :
    (∀ a, Near (Q+d-T) a → (Small R d T ↔ 2*Q < 2*a+289*R+2*d)) ∧
    (∀ b, Near (Q+T) b → (Small R d T ↔ 2*b < 2*Q+289*R+4*d)) ∧
    (∀ c, Near (10*Q+d-2*T) c → (Small R d T ↔ 10*Q < c+289*R+3*d)) := by
  unfold Small Large at *
  refine ⟨?_,?_,?_⟩
  · intro a close
    unfold Near at close
    omega
  · intro b close
    unfold Near at close
    omega
  intro c close
  unfold Near at close
  omega

#print axioms three_values
#print axioms distinguish

/-- Translate the independent-set gap on 284r vertices after
padding by a triangle. The predicate Near uses relative error
one part in a million. Each equivalence alone decides the gap. -/
theorem rational_gap {r d q s a t : Nat} (rpos : 0<r) (dpos : 0<d)
    (orderBound : s ≤ 710*r+6) (baseBound : q < 48*(s+1))
    (bound : t ≤ q) (pad : t+a=284*r+2)
    (gap : 559*r ≤ 4*a ∨ 4*a ≤ 557*r) :
    (∀ u, Near (d*(q+1-t)) u → (559*r ≤ 4*a ↔ 2*(d*q) < 2*u+289*(d*r)+2*d)) ∧
    (∀ w, Near (d*(q+t)) w → (559*r ≤ 4*a ↔ 2*w < 2*(d*q)+289*(d*r)+4*d)) ∧
    (∀ z, Near (d*(10*q+1-2*t)) z → (559*r ≤ 4*a ↔ 10*(d*q) < z+289*(d*r)+3*d)) := by
  have scale := Nat.mul_le_mul_left d (show 1 ≤ r from rpos)
  have lt := Nat.mul_lt_mul_of_pos_left (show q < 34416*r by omega) dpos
  rw [Nat.mul_left_comm d 34416] at lt
  have upper := Nat.mul_le_mul_left d bound
  have small : Small (d*r) d (d*t) ↔ 559*r ≤ 4*a := by
    unfold Small
    rw [←Nat.mul_left_comm d 4,←Nat.mul_left_comm d 577,Nat.mul_comm 8 d,
      ←Nat.mul_add]
    rw [Nat.mul_le_mul_left_iff dpos]
    omega
  have cases : Small (d*r) d (d*t) ∨ Large (d*r) d (d*t) := by
    rcases gap with lo|hi
    · exact .inl (small.mpr lo)
    have h := Nat.mul_le_mul_left d (show 579*r+8 ≤ 4*t by omega)
    rw [Nat.mul_add,Nat.mul_left_comm d 579,Nat.mul_left_comm d 4,Nat.mul_comm d 8] at h
    exact .inr h
  have h := distinguish dpos (by simpa using scale) lt upper cases
  rw [small] at h
  simp only [Nat.mul_add,Nat.mul_sub,Nat.mul_one,Nat.mul_left_comm d 10,
    Nat.mul_left_comm d 2]
  exact h

#print axioms rational_gap

end Packing

end
end Triples
