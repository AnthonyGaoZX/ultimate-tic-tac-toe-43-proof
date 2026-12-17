import UT3.Kernel.NextMove

/-! Independent choices for all prescribed replies, not just separate strategies for each path. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Optimal
open Prefix Late Shift Three Cross Attack

variable {n t : Nat} {x : Bool} {z : Plain} {u : Board} {past rest plan : List Move}
    {A B D : Player} {m : Move}


variable {b d f g i j k p : Sq} {path : List Sq} {K : Sites} {m₁ m₂ m₃ m₄ : Move}

def OptimalX (A : Player) := ∀ D, WonBy A D 43 true start []

theorem simultaneous (f : List Move → Move)
    (valid : ∀ l, Fork l → Achievable (l++[f l])) :
    ∃ A, OptimalX A ∧ ∀ l, Fork l → PossibleFor A (l++[f l]) := by
  refine ⟨Pick f,Pick.optimal f,?_⟩
  intro l fork
  obtain ⟨js,b,d,i,j,k,⟨c,_⟩,rfl⟩ := fork_id.mp fork
  apply follow f (by simp [c.length]) _ (c.fixed (c.options.mp (valid _ fork)))
  intro pre r eq
  obtain ⟨rfl,e⟩ := removeLast eq
  exact e

theorem only_two (fork : Fork plan) :
    ∃ r s, r≠s ∧ ∀ m, Achievable (plan++[m]) ↔ m=r ∨ m=s := by
  obtain ⟨js,b,d,i,j,k,⟨c,no⟩,rfl⟩ := fork_id.mp fork
  have bd := ((opposites _ _).mpr ⟨c.ctx.b4,c.ctx.sum⟩).1.2.2
  exact ⟨(k,b),(k,d),by simp [bd],
    fun m => c.options.trans (by simp only [options23,no,ite_false])⟩

theorem once {B' : Player} {r s : Move}
    (h : Track A B (plan++[r]) x z past)
    (h' : Track A B' (plan++[s]) x z past)
    (tx : (if x then plan.length%2=0 else plan.length%2=1)) : r=s := by
  induction plan generalizing x z past with
  | nil =>
    have play : x=true := by cases x <;> simp_all
    subst x
    have e := h.2.2.choose_spec.1
    have e' := h'.2.2.choose_spec.1
    simp only [ite_true] at e e'
    exact e.symm.trans e'
  | cons m ms ih =>
    apply ih h.2.2.choose_spec.2 h'.2.2.choose_spec.2
    rw [List.length_cons] at tx
    cases x <;> simp only [Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false] at tx ⊢ <;> omega

theorem PossibleFor.unique {r s : Move} (len : plan.length=22)
    (a : PossibleFor A (plan++[r])) (b : PossibleFor A (plan++[s])) : r=s := by
  obtain ⟨B,_,h⟩ := a
  obtain ⟨B',_,h'⟩ := b
  exact once h h' (by simp [len])

#print axioms simultaneous
#print axioms PossibleFor.unique


theorem trackAny (A : Player) (num : 43=past.length+n)
    (len : rest.length+21=n) (pa : plan=past.reverse++rest)
    (t : Fixed (rest++[m]) n x u)
    (hi : ∀ D, WonBy A D n x (view u) past) :
    ∃ r, Track A (prefer plan false 42) (rest++[r]) x (view u) past := by
  induction rest generalizing n x u past with
  | nil =>
    have a : n=21 := by simpa using len.symm
    subst n
    obtain ⟨hx,ho⟩ := ExactLeft.live (by decide : 0<21) t.time
    have leg : m∈(view u).moves := by rw [view_moves];exact t.2.1
    have h : (view u).moves≠[] := List.ne_nil_of_mem leg
    exact ⟨_,hx,ho,h,rfl,trivial⟩
  | cons y ms ih =>
    simp only [List.length_cons] at len
    obtain ⟨current,legal,uniq,next⟩ := (Fixed.eq_2 ..).mp t
    obtain ⟨hx,ho⟩ := ExactLeft.live (by omega) current
    have leg : y∈(view u).moves := by rw [view_moves];exact legal
    have h : (view u).moves≠[] := List.ne_nil_of_mem leg
    let B := prefer plan false 42
    let r := ((if x then A else B) past (view u) h).val
    have go : ∀ D, WonBy A D (n-1) (!x) ((view u).play x r) (r::past) := by
      intro D
      let E := changeAt (past.length+1) B D
      have eq : ((if x then A else E) past (view u) h).val=r := by
        cases x <;> simp [r,E,changeAt]
      have w := hi E
      rw [show n=n-1+1 by omega] at w
      exact (same (fun _ _ => rfl) (after B D)).mp ((step_iff hx ho h eq).mp w)
    have hit : r=y := by
      cases x
      · apply prefers (plan:=plan) (T:=42) (x:=false)
        refine ⟨?_,leg,?_⟩
        · rw [pa,List.getElem?_append_right (by simp)];simp
        simp only [good,Bool.false_eq_true,ite_false,← view_play legal,← plain_equiv]
        exact next.time.2 _ (by omega)
      have m0 : r ∈ (view u).moves := (A past _ h).property
      rw [view_moves] at m0
      apply uniq rfl (by omega) r
      refine ⟨m0,?_⟩
      rw [plain_equiv,view_play m0]
      apply Classical.byContradiction
      intro bad
      exact o_history (past:=r::past) rfl bad A (go _)
    rw [hit,← view_play legal] at go
    obtain ⟨z,w⟩ := ih (by simp only [List.length_cons];omega) (by omega) (by simp [pa]) next go
    exact ⟨z,hx,ho,h,hit,by rw [← view_play legal];exact w⟩

theorem realized (ha : OptimalX A) (fork : Fork plan) :
    ∃ r, PossibleFor A (plan++[r]) ∧ ∀ s, PossibleFor A (plan++[s]) → s=r := by
  obtain ⟨len,m,_,_,ok,_⟩ := fork
  obtain ⟨js,b,d,i,j,k,c,rfl,h⟩ := valid23 len ok
  have win : ∀ D, WonBy A D 43 true (view empty) [] := by rw [view_start];exact ha
  obtain ⟨r,t⟩ := trackAny A rfl (rest:=spine js b d i j k) (by rw [len]) rfl (c.fixed h) win
  rw [view_start] at t
  have a : PossibleFor A (spine js b d i j k++[r]) := by
    refine ⟨_,?_,t⟩
    intro C n hn w
    exact delays (past:=[]) _ rfl (plain43.2 42 (by decide)) C
      (extend_observation _ _ (by omega : n≤42) w)
  exact ⟨r,a,fun _ p => PossibleFor.unique len p a⟩

#print axioms realized


end Optimal
end
end UT3.Kernel
