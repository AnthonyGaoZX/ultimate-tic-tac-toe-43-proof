import UT3.Kernel.UseSet

/-! The complete tenth choice and all prefix values through ply nineteen. O can still choose freely on ply eighteen. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Three
open Guard Late

variable {a b c d f g h i j k p q r t x y z : Sq} {m n l : Nat} {Z U W S T R V L : Sites}
    {v : Profile} {e w : Grid} {B : Goal} {u : Board} {z' : Tile} {o : Option Sq} {turn : Bool}


open Prefix Shift Attack

variable {path : List Sq}

theorem next_time {s : Move} (high : Force (n+2) false u) (no : ¬u.won true=true)
    (leg : s∈u.moves) (low : ExactLeft (n+1) true (u.play false s)) : ExactLeft (n+2) false u := by
  refine ⟨high,?_⟩
  intro m hm win
  exact low.2 n (by omega) (pass (win.weaken (by omega)) no leg)

theorem almost (t : Once u b d d U) (h : Setup u b d U S) (sd : S d) (one : size S=1)
    (many : 4≤size U) (no : ¬ReadyLine b d U) : ExactLeft (2*(6+size U)) false u := by
  have high : Force (2*(6+size U)) false u := by
    rw [plain_equiv]
    exact pre t.op h.stage h.act (by omega)
  rw [show 2*(6+size U)=2*(5+size U)+2 by omega] at high ⊢
  exact next_time high (no_x_win t.basic) t.second.1 (t.secondD h sd one many no).1

theorem openFirst (nd : path.Nodup) (nc : 4∉path) (len : path.length=7)
    (op : Opposite b d) (fresh : b∉path) :
    let u := at17 path b
    let w := u.play false (b,4)
    ExactLeft 25 true w ∧ (∀ m, Best w 24 m ↔ m=(d,b)) ∧
      ExactLeft 24 false (w.play true (d,b)) := by
  let V := others 4 b
  have b4 := Ne.symm op.1.1
  have t := initial nd nc len b4 fresh
  have st := Stamp.begin nd nc len b4 fresh
  have board := freed t st
  have seven := num_others t.ne
  obtain ⟨_,_,_,safe,win⟩ := t.free
  rw [seven] at win
  have only (m : Move) (best : Best ((at17 path b).play false (b,4)) 24 m) : m=(d,b) := by
    rcases m with ⟨h,j⟩
    rw [show 24=2*(5+size (others 4 b)) by omega] at best
    obtain ⟨oh,opts⟩ := t.options (by omega) best
    obtain ⟨rfl,rfl⟩ := board.onlyReply op oh oh oh (exception_self b h)
      (by simp [without]) (fun i wi ni => (ni wi.1).elim) (opts.imp_right And.left) best
    rfl
  have od : others 4 b d := ⟨Ne.symm op.1.2.1,Ne.symm op.1.2.2⟩
  have p := op.1.2.1
  have after := (t.special op od (.inl rfl) (.inr rfl) (Ne.symm p)).2.2
  have two := num_pair p
  have setup := (setup17 nd nc len op fresh).first op (.inl rfl) two
  have eq : without (others 4 b) d = ordinary b d := rfl
  rw [eq] at after
  have one : size (without (pair 4 d) 4)=1 := by
    have drop := drop_eq (S:=pair 4 d) (p:=4) (.inl rfl)
    unfold without;omega
  have no : ¬ReadyLine b d (ordinary b d) := by
    rintro ⟨l,hl,all⟩
    exact noLine.pair d b l hl (fun i hi => .inl ((all i hi).resolve_right (by grind)))
  have exact19 := almost after setup ⟨.inr rfl,Ne.symm p⟩ one (by rw [op.ordinary6];decide) no
  rw [op.ordinary6] at exact19
  exact ⟨prior win safe only exact19,Late.single win safe only,exact19⟩

def reply19 (b d j : Sq) : Move := if j=4 then (d,b) else (j,b)

theorem tenth (nd : path.Nodup) (nc : 4∉path) (len : path.length=7)
    (b4 : b≠4) (sum : b.val+d.val=8) (fresh : b∉path) :
    let u := at17 path b
    ExactLeft 26 false u ∧
    (∀ i j, (i,j)∈u.moves ↔ i=b ∧ j≠b) ∧
    ∀ j, j≠b →
      let w := u.play false (b,j)
      ExactLeft 25 true w ∧ (∀ m, Best w 24 m ↔ m=reply19 b d j) ∧
        ExactLeft 24 false (w.play true (reply19 b d j)) := by
  have t := initial nd nc len b4 fresh
  have many := num_others t.ne
  have ex := t.time
  rw [many] at ex
  refine ⟨ex,?_,?_⟩
  · intro i j
    have slot : grid (at17 path b) b 4 := by rw [t.slots];exact .inr ⟨rfl,rfl⟩
    rw [move_iff,t.act,aim_open slot,allows_some,t.slots]
    unfold circle edge wheel others;grind
  intro j jb
  by_cases j4 : j=4
  · subst j
    simp only [reply19,ite_true]
    exact openFirst nd nc len ((opposites _ _).mpr ⟨b4,sum⟩) fresh
  simp only [reply19,ite_eq_right j4]
  have oj : others 4 b j := ⟨j4,jb⟩
  have correct := t.reply oj
  have high := t.accurate oj
  rw [many] at high correct
  exact ⟨high,correct,exactStep high ((correct _).mpr rfl)⟩

#print axioms tenth

end Three
end
end UT3.Kernel
