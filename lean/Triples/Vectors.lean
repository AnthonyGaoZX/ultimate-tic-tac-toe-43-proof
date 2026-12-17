import Triples.Count

namespace Triples
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000

namespace Vectors

/- Enumeration of all vectors over a specified finite alphabet.
No finiteness or counting axioms are used. -/
variable {A : Type} {k : Nat} {L : List A}

def extend (a : A) (v : Fin k → A) : Fin (k+1) → A :=
  Fin.cases (motive:=fun _ => A) a v

theorem head_eq {a b : A} {x y : Fin k → A}
    (eq : extend a x = extend b y) : a=b := by
  simpa [extend] using congrFun eq 0

theorem tail_eq {a b : A} {x y : Fin k → A}
    (eq : extend a x = extend b y) : x=y := by
  funext i
  simpa [extend] using congrFun eq i.succ

def tuples (L : List A) : (k : Nat) → List (Fin k → A)
  | 0 => [fun i => Fin.elim0 i]
  | r+1 => L.flatMap fun a => (tuples L r).map (extend a)

theorem covers (all : ∀ a, a ∈ L) (v : Fin k → A) : v ∈ tuples L k := by
  induction k with
  | zero =>
    have eq : v = fun i => Fin.elim0 i := by funext i; exact Fin.elim0 i
    simp [tuples,eq]
  | succ k ih =>
    rw [tuples]
    refine List.mem_flatMap.mpr ⟨v 0,all _,List.mem_map.mpr
      ⟨fun i => v i.succ,ih _,?_⟩⟩
    funext i
    cases i using Fin.cases <;> simp [extend]

theorem nodup (nd : L.Nodup) (k : Nat) : (tuples L k).Nodup := by
  induction k with
  | zero => simp [tuples]
  | succ k ih =>
    rw [tuples,List.Nodup,List.pairwise_flatMap]
    constructor
    · intro a _
      apply List.pairwise_map.mpr
      exact List.Pairwise.imp (fun h eq => h (tail_eq eq)) ih
    · apply List.Pairwise.imp _ nd
      intro a b ne x hx y hy eq
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
      exact ne (head_eq eq)

theorem length (L : List A) (k : Nat) : (tuples L k).length = L.length^k := by
  induction k with
  | zero => simp [tuples]
  | succ k ih =>
    rw [tuples,List.length_flatMap]
    simp only [List.length_map,ih]
    rw [show (fun _ : A => L.length^k) = Function.const A (L.length^k) from rfl,
      List.map_const,List.sum_replicate_nat,Nat.pow_succ,Nat.mul_comm]

variable (nd : L.Nodup) (a : A)

def puncture (L : List A) (nd : L.Nodup) (a : A) : List {x : A // x≠a} :=
  (L.erase a).attachWith (fun x => x≠a) (fun _ mem => (nd.mem_erase_iff.mp mem).1)

theorem puncture_mem (all : ∀ x, x ∈ L) (x : {x : A // x≠a}) :
    x ∈ puncture L nd a := by
  rw [puncture,List.mem_attachWith,nd.mem_erase_iff]
  exact ⟨x.property,all _⟩

theorem puncture_nd : (puncture L nd a).Nodup := by
  have m : ((puncture L nd a).map fun x => id x.val).Nodup := by
    rw [puncture,List.attachWith_map_val,List.map_id]
    exact nd.erase a
  apply List.Pairwise.imp _ (List.pairwise_map.mp m)
  intro x y ne e
  exact ne (congrArg (fun z => id z.val) e)

theorem puncture_length (h : a ∈ L) :
    (puncture L nd a).length = L.length-1 := by
  rw [puncture,List.length_attachWith,List.length_erase_of_mem h]

end Vectors

end
end Triples
