import UT3.Kernel.CountSeven

/-! Only 8 × 8 × 7 × 6 triples of peripheral exits have to be added up. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Optimal
open Prefix Late Shift Three Cross Attack

variable {n t : Nat} {x : Bool} {z : Plain} {u : Board} {past rest plan : List Move}
    {A B D : Player} {m : Move}


variable {b d f g i j k p : Sq} {path : List Sq} {K : Sites} {m₁ m₂ m₃ m₄ : Move}

def kept (b i j x : Sq) := x != b && x != i && x != j

def after3 (b i j k x : Sq) := kept b i j x && x != k

def hot (b d i j k x : Sq) :=
  x==d || (x != 4 && x != b && x != d && !after3 b i j k x)

def score (b d i j k : Sq) : Nat :=
  let T := after3 b i j k
  if kept b i j 4 || kept b i j d then
    if T 4 || T d then
      if !(T 4 && T d) && aligns (hot b d i j k) then 4 else 5
    else 6
  else 11

def addExits (b d : Sq) :=
  tally fun i => if i != b then
    tally fun j => if j != b && j != i then
      tally fun k => if kept b i j k then score b d i j k else 0
    else 0
  else 0

@[simp] theorem kept_iff : kept b i j p=true ↔ rest21 b i j p := by
  simp [kept,rest21,rest19,firstK,without]

@[simp] theorem after3_iff : after3 b i j k p=true ↔ without (rest21 b i j) k p := by
  simp [after3,without]

theorem hot_iff : hot b d i j k p=true ↔
    p=d ∨ ordinary b d p ∧ ¬without (rest21 b i j) k p := by
  rw [hot,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,after3_iff]
  simp [ordinary,outer,others]

theorem ready_iff :
    aligns (hot b d i j k)=true ↔ ReadyLine b d (without (rest21 b i j) k) := by
  rw [aligns,List.any_eq_true,ReadyLine]
  apply exists_congr
  rintro ⟨a,p,q⟩
  apply and_congr_right;intro _
  rw [touch_three]
  simp only [Bool.and_eq_true,hot_iff,and_assoc]

theorem score_eq (b d i j k : Sq) : score b d i j k=amount b d (rest21 b i j) k := by
  dsimp only [score,amount]
  have a : (!(after3 b i j k 4 && after3 b i j k d))=true ↔
      ¬(without (rest21 b i j) k 4 ∧ without (rest21 b i j) k d) := by
    rw [Bool.not_eq_true',Bool.eq_false_iff,ne_eq,Bool.and_eq_true,after3_iff,after3_iff]
  simp only [Bool.or_eq_true,Bool.and_eq_true,a,after3_iff,kept_iff,ready_iff]

theorem c7_eq (b d : Sq) : c7 b d=addExits b d := by
  unfold c7 c5 c3 sumOver addExits
  simp only [Bool.and_eq_true,bne_iff_ne,kept_iff,score_eq]
  unfold rest21 rest19 firstK without
  simp only

def opp (b : Sq) : Sq := ⟨8-b.val,by omega⟩

theorem opp_sum (b : Sq) : b.val+(opp b).val=8 := by unfold opp;dsimp;omega

def perExit (b : Sq) := if b.val%2=0 then 1752 else 1764

set_option maxHeartbeats 24000000 in
theorem subtotal : ∀ b : Sq, b≠4 → addExits b (opp b)=perExit b := by decide +kernel

theorem counted7 (b4 : b≠4) : Count (Last7 b (opp b)) (perExit b) := by
  rw [← subtotal b b4,← c7_eq]
  exact total7 ((opposites _ _).mpr ⟨b4,opp_sum b⟩)

#print axioms counted7

end Optimal
end
end UT3.Kernel
