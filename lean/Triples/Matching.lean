import Triples.Range

namespace Triples
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000

namespace Matching
/- Vertices are listed without repetition. The relation R x p means
that p covers x. Two vertices can be matched if some p covers both.
A matching consists of disjoint pairs plus the unmatched singletons. -/
inductive Pack {X P : Type} (R : X → P → Prop) : List X → Nat → Prop
  | nil : Pack R [] 0
  | single {L : List X} {k : Nat} (x : X) : Pack R L k → Pack R (x::L) k
  | pair {L : List X} {k : Nat} {x y : X} {p : P} :
      R x p → R y p → Pack R L k → Pack R (x::y::L) (k+1)
  | reorder {A B : List X} {k : Nat} : A.Perm B → Pack R A k → Pack R B k

variable {X P : Type} {R : X → P → Prop} {L : List X} {k : Nat} {C : List P}

def Covers (R : X → P → Prop) (L : List X) (C : List P) :=
  ∀ x ∈ L, ∃ p ∈ C, R x p
def Maximum (R : X → P → Prop) (L : List X) (k : Nat) :=
  Pack R L k ∧ ∀ j, Pack R L j → j ≤ k

theorem Pack.count (pack : Pack R L k) : 2*k ≤ L.length := by
  induction pack with
  | nil => simp
  | single _ _ ih => simp; omega
  | pair _ _ _ ih => simp; omega
  | reorder perm _ ih => rw [← perm.length_eq]; exact ih

theorem exists_max (R : X → P → Prop) (L : List X) :
    ∃ k, Maximum R L k := by
  have zero : Pack R L 0 := by
    induction L with
    | nil => exact .nil
    | cons x l ih => exact .single x ih
  exact max_below (Pack R L) zero L.length (fun _ p => by have := p.count; omega)

theorem Pack.cover (pack : Pack R L k) (all : ∀ x ∈ L, ∃ p, R x p) :
    ∃ C : List P, Covers R L C ∧ C.length + k = L.length := by
  induction pack with
  | nil => exact ⟨[],by simp [Covers],rfl⟩
  | @single L k x _ ih =>
    obtain ⟨p,xp⟩ := all x (by simp)
    obtain ⟨C,cov,len⟩ := ih fun y hy => all y (by simp [hy])
    refine ⟨p::C,?_,by simp; omega⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|old
    · exact ⟨p,by simp,xp⟩
    obtain ⟨q,hq,yq⟩ := cov _ old
    exact ⟨q,by simp [hq],yq⟩
  | @pair L k x y p xp yp _ ih =>
    obtain ⟨C,cov,len⟩ := ih fun z hz => all z (by simp [hz])
    refine ⟨p::C,?_,by simp; omega⟩
    intro z hz
    simp only [List.mem_cons] at hz
    rcases hz with rfl|rfl|old
    · exact ⟨p,by simp,xp⟩
    · exact ⟨p,by simp,yp⟩
    obtain ⟨q,hq,yq⟩ := cov _ old
    exact ⟨q,by simp [hq],yq⟩
  | reorder perm _ ih =>
    obtain ⟨C,cov,len⟩ := ih fun x h => all x (perm.subset h)
    exact ⟨C,fun x h => cov x (perm.symm.subset h),len.trans perm.length_eq⟩

def Twice (R : X → P → Prop) (L : List X) :=
  ∀ p, (L.filter (fun x => decide (R x p))).length ≤ 2

theorem from_cover (cov : Covers R L C) (tiny : Twice R L) :
    ∃ k, Pack R L k ∧ L.length ≤ C.length + k := by
  induction C generalizing L with
  | nil =>
    cases L with
    | nil => exact ⟨0,.nil,by simp⟩
    | cons x t =>
      obtain ⟨_,m,_⟩ := cov x (by simp)
      simp at m
  | cons p tail ih =>
    let test := fun x => decide (R x p)
    let A := L.filter test
    let B := L.filter (fun x => !test x)
    have perm : (A++B).Perm L := List.filter_append_perm test L
    have short : A.length ≤ 2 := tiny p
    have covered (x : X) (hx : x∈A) : R x p := of_decide_eq_true (List.mem_filter.mp hx).2
    have rest : Covers R B tail := by
      intro x hx
      obtain ⟨m,h⟩ := List.mem_filter.mp hx
      obtain ⟨q,mem,link⟩ := cov x m
      rcases List.mem_cons.mp mem with eq|other
      · subst q
        simp [test,link] at h
      exact ⟨q,other,link⟩
    have twice : Twice R B := by
      intro q
      exact Nat.le_trans (List.Sublist.length_le
        (List.Sublist.filter (fun x => decide (R x q)) (show B.Sublist L from List.filter_sublist)))
        (tiny q)
    obtain ⟨k,pairs,num⟩ := ih rest twice
    have whole : ∃ j, Pack R (A++B) j ∧ (A++B).length ≤ (p::tail).length+j := by
      generalize A = a at covered short ⊢
      match a with
      | [] => exact ⟨k,pairs,by simp; omega⟩
      | [x] => exact ⟨k,.single x pairs,by simp; omega⟩
      | [x,y] => exact ⟨k+1,.pair (covered x (by simp)) (covered y (by simp)) pairs,
          by simp; omega⟩
      | _::_::_::_ => simp at short
    obtain ⟨j,pack,len⟩ := whole
    exact ⟨j,.reorder perm pack,by rw [← perm.length_eq]; exact len⟩

theorem cover_iff (all : ∀ x ∈ L, ∃ p, R x p) (tiny : Twice R L)
    (best : Maximum R L k) (n : Nat) :
    (∃ C : List P, Covers R L C ∧ C.length ≤ n) ↔ L.length ≤ n+k := by
  constructor
  · rintro ⟨_,cov,nc⟩
    obtain ⟨j,set,len⟩ := from_cover cov tiny
    have := best.2 j set
    omega
  intro budget
  obtain ⟨C,cov,len⟩ := best.1.cover all
  exact ⟨C,cov,by omega⟩

#print axioms cover_iff
end Matching

end
end Triples
