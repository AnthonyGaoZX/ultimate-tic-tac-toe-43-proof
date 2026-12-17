import UT3.Kernel.Numbers

/-! How many choices of plies 23 and 24 preserve the deadline for a fixed prefix? -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Optimal
open Prefix Late Shift Three Cross Attack

variable {n t : Nat} {x : Bool} {z : Plain} {u : Board} {past rest plan : List Move}
    {A B D : Player} {m : Move}


variable {b d f g i j k p : Sq} {path : List Sq} {K : Sites} {m₁ m₂ m₃ m₄ : Move}

def guard24 (b d : Sq) (K : Sites) (k : Sq) (m : Move) : Sites :=
  fun p => dest24 b d K k m p ∧ ¬fast24 b d (without K k) p

def amount (b d : Sq) (K : Sites) (k : Sq) : Nat :=
  let T := without K k
  if K 4 ∨ K d then
    if T 4 ∨ T d then
      if ¬(T 4 ∧ T d) ∧ ReadyLine b d T then 4 else 5
    else 6
  else 11

theorem lastFast (sp : pair 4 d p) : ReadyLine b d (without K p) ↔ ReadyLine b d K := by
  have no : ¬ ordinary b d p := by
    unfold ordinary outer others
    unfold pair at sp;grind
  unfold ReadyLine
  apply exists_congr;intro l
  apply and_congr_right;intro _
  apply forall_congr';intro i
  apply forall_congr';intro _
  unfold without;grind

theorem fast_simple : fast24 b d K p ↔ pair 4 d p ∧ ¬(K 4 ∧ K d) ∧ ReadyLine b d K := by
  unfold fast24
  apply and_congr_right;intro sp
  rw [lastFast sp]

theorem amount_before (five : size K=5) (remain : K 4 ∨ K d) :
    size (fun p => K p ∧ ¬fast24 b d K p) =
      if ¬(K 4 ∧ K d) ∧ ReadyLine b d K then 4 else 5 := by
  split
  · rename_i yes
    have hit : ∃ a, K a ∧ ∀ p, K p → (fast24 b d K p ↔ p=a) := by
      rcases remain with left|right
      · refine ⟨4,left,?_⟩
        intro p kp
        rw [fast_simple]
        unfold pair;grind
      refine ⟨d,right,?_⟩
      intro p kp
      rw [fast_simple]
      unfold pair;grind
    obtain ⟨a,ka,iff⟩ := hit
    have rem : size (without K a)+1=size K := drop_eq ka
    have eq : (fun p => K p ∧ ¬fast24 b d K p)=without K a := by
      funext p;unfold without;grind
    rw [eq];omega
  rename_i no
  rw [← five];apply size_eq
  intro p
  rw [fast_simple];grind

theorem amount_one (op : Opposite b d) (six : size K=6) (ok : K k) (yes : K 4 ∨ K d) :
    size (guard24 b d K k m)=amount b d K k := by
  unfold guard24 dest24
  simp only [amount,yes,ite_true]
  have drop : size (without K k)+1=size K := drop_eq ok
  split
  · rename_i rem
    exact amount_before (by omega) rem
  rw [← op.ordinary6];apply size_eq
  intro p
  rw [fast_simple]
  unfold ordinary outer others pair;grind

theorem amount_two (op : Opposite b d) (wk : ordinary b d k) (no : ¬(K 4 ∨ K d)) :
    size (guard24 b d K k (k,b)) + size (guard24 b d K k (k,d))=amount b d K k := by
  have db := Ne.symm op.1.2.2
  unfold guard24 dest24
  simp only [amount,no,db,ite_false,ite_true]
  have a : ∀ p, ordinary b d p → ¬fast24 b d (without K k) p :=
    fun p wp bad => bad.1.elim wp.1.1 wp.2
  have c : size (without (ordinary b d) k)+1=6 := (drop_eq wk).trans op.ordinary6
  rw [size_eq (S:=fun p => ordinary b d p ∧ ¬fast24 b d (without K k) p)
        (T:=ordinary b d) (by grind),
      size_eq (S:=fun p => without (ordinary b d) k p ∧ ¬fast24 b d (without K k) p)
        (T:=without (ordinary b d) k) (fun p => ⟨And.left,fun y => ⟨y,a p y.1⟩⟩),op.ordinary6]
  omega

def last2 (b d : Sq) (K : Sites) (k : Sq) (m : Move) (l : List Move) :=
  ∃ r, Final b d K k m r ∧ l=[m,r]

theorem total2 (b d : Sq) (K : Sites) (k : Sq) (m : Move) :
    Count (last2 b d K k m) (size (guard24 b d K k m)) := by
  let label := src24 b d K k m
  have c := (bySite (guard24 b d K k m)).map (fun p => [m,(label,p)]) (by simp)
  apply c.congr
  intro l
  constructor
  · rintro ⟨p,y,rfl⟩
    exact ⟨(label,p),⟨rfl,y⟩,rfl⟩
  rintro ⟨⟨a,p⟩,⟨eq,y⟩,rfl⟩
  dsimp only at eq;subst a
  exact ⟨p,y,rfl⟩

def lastBy (b d : Sq) (K : Sites) (k : Sq) (l : List Move) :=
  ∃ m, options23 b d K k m ∧ last2 b d K k m l

theorem totalBy (op : Opposite b d) (six : size K=6) (ok : K k)
    (sub : ∀ x, K x → x≠b) :
    Count (lastBy b d K k) (amount b d K k) := by
  by_cases yes : K 4 ∨ K d
  · rw [← amount_one (m:=rule b d K k) op six ok yes]
    exact (total2 _ _ _ _ _).congr (by simp [lastBy,options23,yes])
  have wk : ordinary b d k := ⟨⟨by grind,sub k ok⟩,by grind⟩
  have bd := op.1.2.2
  have dis : ∀ l, last2 b d K k (k,b) l → ¬last2 b d K k (k,d) l := by
    unfold last2;grind
  rw [← amount_two op wk yes]
  apply ((total2 _ _ _ _ _).union (total2 _ _ _ _ _) dis).congr
  intro l
  simp [lastBy,options23,yes]

#print axioms totalBy

end Optimal
end
end UT3.Kernel
