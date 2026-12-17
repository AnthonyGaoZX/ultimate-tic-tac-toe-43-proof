import Triples.Ternary

namespace Triples
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000

namespace Ternary

open Quasigroup Quasigroup.Space
variable {k : Nat} {S : SetV (Point k)} {x y z : Point k}

/-- Reflect through a point. -/
theorem reflection (x : Point k) : Relabel (op x) := by
  refine ⟨fun _ _ h => left_cancel h,?_⟩
  intro a b c line
  obtain ⟨ne,rfl⟩ := through_iff.mp line
  refine through_iff.mpr ⟨fun h => ne (left_cancel h),?_⟩
  funext i
  exact (show ∀ a b c,
    third (third a b) (third a c)=third a (third b c) by decide) (x i) (a i) (b i)

theorem orbit_line (ne : x≠y) (z : Point k) :
    through z (shift x y z) (shift x y (shift x y z)) := by
  refine through_iff.mpr ⟨Ne.symm (no_fixed ne z),?_⟩
  funext i
  exact (show ∀ a b c, third c (third a (third b c)) =
    third a (third b (third a (third b c))) by decide) (x i) (y i) (z i)

theorem avoid_three (ind : noLine S) (line : through x y z) :
    bit (S x) + bit (S y) + bit (S z) ≤ 2 := by
  have no := ind.excludes line
  have := bit_le (S x)
  have := bit_le (S y)
  have := bit_le (S z)
  by_cases sx : S x
  · by_cases sy : S y
    · rw [bit_false (no sx sy)]
      omega
    rw [bit_false sy]
    omega
  rw [bit_false sx]
  omega

theorem avoid_two (ind : noLine S) (sx : S x) (ne : x≠z) :
    bit (S z) + bit (S (op x z)) ≤ 1 := by
  have h := avoid_three ind (through_iff.mpr ⟨ne,rfl⟩)
  rw [bit_true sx] at h
  omega

theorem orbit_step (out : ¬trio x y (op x y) z) :
    ¬trio x y (op x y) (shift x y z) := by
  have h := (automorphism x y).1
  have e : shift x y (op x y) = x := by
    rw [shift,comm x y,inv,idem]
  have g : shift x y x = y := by rw [shift,comm y x,inv]
  have j : shift x y y = op x y := by rw [shift,idem]
  rintro (eq|eq|eq)
  · exact out (.inr (.inr (h (eq.trans e.symm))))
  · exact out (.inl (h (eq.trans g.symm)))
  exact out (.inr (.inl (h (eq.trans j.symm))))

theorem count_six (ind : noLine S) (ne : x≠y) (hx : S x) (hy : S y) (z : Point k) :
    let f := shift x y
    let g := op x
    bit (S z) + bit (S (f z)) + bit (S (f (f z))) +
      (bit (S (g z)) + bit (S (g (f z))) + bit (S (g (f (f z))))) ≤
      bit True + bit True + bit (trio x y (op x y) z) + bit (trio x y (op x y) z) := by
  have line := orbit_line ne z
  have up := avoid_three ind line
  have low := avoid_three ind ((reflection x).2 _ _ _ line)
  dsimp only
  rw [bit_true trivial]
  by_cases base : trio x y (op x y) z
  · rw [bit_true base]
    omega
  rw [bit_false base]
  have both {u} (out : ¬trio x y (op x y) u) :
      bit (S u)+bit (S (op x u)) ≤ 1 ∧
      bit (S u)+bit (S (op x (shift x y u))) ≤ 1 := by
    refine ⟨avoid_two ind hx (fun e => out (.inl e.symm)),?_⟩
    rw [shift,inv]
    exact avoid_two ind hy (fun e => out (.inr (.inl e.symm)))
  obtain ⟨a,b⟩ := both base
  obtain ⟨c,d⟩ := both (orbit_step base)
  obtain ⟨e,h⟩ := both (orbit_step (orbit_step base))
  rw [cycle] at h
  by_cases hz : S z
  · simp only [bit_true hz] at *
    omega
  simp only [bit_false hz] at *
  by_cases sy : S (shift x y z)
  · simp only [bit_true sy] at *
    omega
  simp only [bit_false sy] at *
  omega

/-- Sum over the six points off a fixed secant in each affine
plane through it. Inside the secant this count has multiplicity two. -/
theorem secant_bound (ind : noLine S) : 3 * size S ≤ 3^(k+2)+3 := by
  by_cases two : ∃ x y, S x ∧ S y ∧ x≠y
  · obtain ⟨x,y,hx,hy,ne⟩ := two
    let f := shift x y
    let g := op x
    let R := trio x y (op x y)
    have card : size R ≤ 3 := by
      have h := union_bound (fun i => i=x) (pair y (op x y))
      have o : size (fun i => i=x) = 1 := bit_unit _
      have tw := num_pair (Quasigroup.distinct ne).2.2
      exact Nat.le_trans h (by omega)
    have eq := tally_le (count_six ind ne hx hy)
    simp only [tally_plus] at eq
    have rs := reflection x
    have fs := automorphism x y
    have a : size (fun z => S (f z))=size S := fs.card _
    have b : size (fun z => S (f (f z)))=size S :=
      (fs.card (fun z => S (f z))).trans a
    have c : size (fun z => S (g z))=size S := rs.card _
    have d : size (fun z => S (g (f z)))=size S :=
      (fs.card (fun z => S (g z))).trans c
    have e : size (fun z => S (g (f (f z))))=size S :=
      (fs.card (fun z => S (g (f z)))).trans d
    have all : size (fun _ : Point k => True) = 3^(k+2) :=
      size_all.trans (Table.order.symm.trans (count k))
    change size S+size (fun z => S (f z))+size (fun z => S (f (f z))) +
      (size (fun z => S (g z))+size (fun z => S (g (f z)))+
      size (fun z => S (g (f (f z))))) ≤
      size (fun _ : Point k => True)+size (fun _ : Point k => True)+size R+size R at eq
    omega
  have small := (small_iff (S:=S)).mpr fun a b sa sb =>
    Classical.byContradiction fun ab => two ⟨a,b,sa,sb,ab⟩
  exact Nat.le_trans (show 3 * size S ≤ 3 by omega) (Nat.le_add_left _ _)

theorem margin (k : Nat) (S : SetV (Point (k+1))) (ind : noLine S) :
    2 * size S + 7 ≤ 3^(k+3) := by
  have h : 3 * size S ≤ 3^(k+3)+3 := secant_bound ind
  have lo : 3^3 ≤ 3^(k+3) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

#print axioms secant_bound

end Ternary

end
end Triples
