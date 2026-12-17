import Triples.Quasigroup

namespace Triples
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000

namespace Quasigroup

open Space
variable {V : Type} [Space V]

/-- A set closed under a fixed-point-free map of order three
has cardinality a multiple of three. Remove one orbit at a time. -/
theorem orbits (f : V → V) (cyc : ∀ x, f (f (f x)) = x) (free : ∀ x, f x ≠ x)
    (T : SetV V) (closed : ∀ x, T x → T (f x)) : ∃ q, size T = 3 * q := by
  suffices ∀ n (S : SetV V), size S ≤ n → (∀ x, S x → S (f x)) →
      ∃ q, size S = 3 * q from this (size T) T (Nat.le_refl _) closed
  intro n
  induction n with
  | zero =>
    intro S card _
    exact ⟨0,by omega⟩
  | succ n ih =>
    intro S card stay
    by_cases pos : 0 < size S
    · obtain ⟨x,hx⟩ := pick pos
      have hy := stay x hx
      have hz := stay _ hy
      have yx := free x
      have zy := free (f x)
      have zx : f (f x) ≠ x := by
        intro eq
        exact yx ((congrArg f eq).symm.trans (cyc x))
      let A := fun y => S y ∧ y≠x
      let B := fun y => A y ∧ y≠f x
      let C := fun y => B y ∧ y≠f (f x)
      have da : size A + 1 = size S := drop_eq hx
      have db : size B + 1 = size A := drop_eq (S:=A) (p:=f x) ⟨hy,yx⟩
      have dc : size C + 1 = size B := drop_eq (S:=B) (p:=f (f x)) ⟨⟨hz,zx⟩,zy⟩
      have inj {u v} (e : f u = f v) : u=v := by
        have := congrArg (fun z => f (f z)) e
        simpa only [cyc] using this
      have invC (u) (hu : C u) : C (f u) := by
        exact ⟨⟨⟨stay u hu.1.1.1,fun eq => hu.2 (inj (eq.trans (cyc x).symm))⟩,
          fun eq => hu.1.1.2 (inj eq)⟩,fun eq => hu.1.2 (inj eq)⟩
      obtain ⟨q,eq⟩ := ih C (by omega) invC
      exact ⟨q+1,by omega⟩
    exact ⟨0,by omega⟩

/-- Equality in the elementary pairing bound forces the complement
to be closed under completing pairs to lines. -/
theorem closed_complement {T : SetV V} (ok : noLine T)
    (large : (points (V:=V)).length < 2 * size T) {x y : V}
    (hx : ¬T x) (hy : ¬T y) : ¬T (op x y) := by
  by_cases h : x=y
  · subst y
    rwa [idem]
  intro inside
  have line : through x y (op x y) := through_iff.mpr ⟨h,rfl⟩
  have sub : ∀ i, T i → others x y i :=
    fun _ ht => ⟨fun e => hx (e ▸ ht),fun e => hy (e ▸ ht)⟩
  have est := pairing_off sts line sub inside ok
  have len : (points (V:=V)).length = Table.extra V + 7 := Table.order
  omega

end Quasigroup

end
end Triples
