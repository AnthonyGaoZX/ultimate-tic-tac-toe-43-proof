import UT3.Kernel.Ninth

/-! The ply-23 positions with one field k an X mark closer than the others. The special k links are f→k→d. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Cross
open Guard Late Prefix Shift Attack Three

variable {a b c d f g h i j k p q r t x y z : Sq} {m n l : Nat} {Z U W S T R V L P D J K : Sites}
    {v : Profile} {e w : Grid} {B : Goal} {u : Board} {z' : Tile} {o : Option Sq} {turn : Bool}


def crossed (b d k f : Sq) :=
  let W := ordinary b d
  edge (edge (fans d b W (without W k) (without W k)) f k) k d

structure Port (u : Board) (b d k f : Sq) : Prop where
  op : Opposite b d
  wk : ordinary b d k
  hub : f=b ∨ f=d
  slots : grid u=crossed b d k f
  act : u.active=aim (grid u) f
  basic : ∀ i, i≠d → 1≤charge u i
  two : ∀ i, plus (without (ordinary b d) k) b i → 2≤charge u i

theorem Port.afterSecond (t : Duel u b d (without (ordinary b d) k) (ordinary b d))
    (wk : ordinary b d k) : Port u b d k d := by
  refine ⟨t.op,wk,.inr rfl,?_,t.act,t.basic,?_⟩
  · rw [t.slots]
    apply grid_eq;unfold crossed edge fans without;grind
  intro i y
  exact t.two i (y.elim (fun a => .inr ⟨a,a.1⟩) Or.inl)

theorem Port.afterChoice (t : Duel u b d (ordinary b d) (ordinary b d))
    (wk : ordinary b d k) : Port (pairPlay u d k k b) b d k b := by
  obtain ⟨o,act⟩ := t.out wk
  have kd := wk.2
  have kb := wk.1.2
  have bd := t.op.1.2.2
  have x : (k,b)∈(u.play false (d,k)).moves := by
    apply (move_iff _ _ _).mpr
    refine ⟨.inr act,?_⟩
    rw [grid_play o,t.slots]
    exact ⟨.inr (.inr (.inr (.inr ⟨rfl,wk⟩))),by grind⟩
  refine ⟨t.op,wk,.inl rfl,?_,next_active _ _ _ _,?_,?_⟩
  · rw [pairPlay,grid_play x,grid_play o,t.slots]
    apply grid_eq
    unfold ordinary outer others at wk
    unfold crossed edge fans erase without ordinary outer others;grind
  · intro i id
    by_cases ik : i=k
    · subst i
      have a := t.two k (.inr ⟨wk,wk⟩)
      have y := cost_pair o x k
      simp at y;omega
    simpa [ik] using Nat.le_trans (t.basic i id) (cost_pair o x i)
  intro i y
  have ik : i≠k := by unfold plus without at y;grind
  have two := t.two _ (y.elim (fun a => .inr ⟨a.1,a.1⟩) Or.inl)
  simpa [ik] using Nat.le_trans two (cost_pair o x i)

theorem Port.live (t : Port u b d k f) : ¬u.won true=true := noOne t.basic

theorem Port.row (t : Port u b d k f) : grid u f=ordinary b d := by
  have hub := t.hub
  have bd := t.op.1.2.2
  have wk := t.wk
  rw [t.slots]
  funext
  unfold crossed edge fans without ordinary outer others
  unfold ordinary outer others at wk;grind

theorem Port.moves (t : Port u b d k f) (i j : Sq) : (i,j)∈u.moves ↔ i=f ∧ ordinary b d j := by
  have openK : grid u f k := by rw [t.row];exact t.wk
  rw [move_iff,t.act,aim_open openK,allows_some]
  by_cases fi : f=i
  · subst i;rw [t.row]
  grind

theorem Port.bound (t : Port u b d k f) (wp : ordinary b d p) :
    Secure 9 (erase (grid u) f p) (some p) (Held b d (without (ordinary b d) k)) := by
  let W := ordinary b d
  have wk := t.wk
  have hub := t.hub
  have bd := t.op.1.2.2
  rw [t.slots]
  by_cases pk : p=k
  · subst p
    have eq : erase (crossed b d k f) f k=erase (fans d b W (without W k) W) d k := by
      apply grid_eq
      unfold W crossed erase edge fans without ordinary outer others
      unfold ordinary outer others at wk;grind
    rw [eq]
    obtain ⟨S,h,safe,sk⟩ := one4 t.op wk
    have drop : size (without W k)+1=6 := (drop_eq wk).trans t.op.ordinary6
    have six : size W=6 := h.six
    have sub : ∀ i, without W k i → W i := fun _ y => y.1
    apply (h.forced sub (R:=W) (fun _ a => a) (by omega) (by omega)
      (n:=9) (by omega) wk sk).mono
    exact fun _ cap => fromCap cap (fun i wi no => ⟨wi,fun v => no (v.symm ▸ sk)⟩) safe
  obtain ⟨g,move⟩ : ∃ g, f=b ∧ g=d ∨ f=d ∧ g=b := by
    rcases hub with eq|eq
    · exact ⟨d,.inl ⟨eq,rfl⟩⟩
    exact ⟨b,.inr ⟨eq,rfl⟩⟩
  have s : Dual b d f g k p W (left4 W p k) := ⟨t.op,move,rfl,rfl,wk,wp,pk⟩
  have eq : erase (crossed b d k f) f p=entry f g d k p W (left4 W p k) := by
    have z := s.flags
    apply grid_eq
    change ∀ i j, erase (edge (edge (fans d b W (without W k) (without W k)) f k) k d)
      f p i j ↔ _
    unfold erase edge fans left4 entry without;grind
  rw [eq];exact s.nine

theorem Port.exact (t : Port u b d k f) (wp : ordinary b d p) (high : Force 20 false u) :
    ExactLeft 19 true (u.play false (f,p)) := by
  have o := (t.moves _ _).mpr ⟨rfl,wp⟩
  have pp : grid (u.play false (f,p)) p p := by
    have hub := t.hub
    have pd := wp.2
    have pb := wp.1.2
    rw [grid_play o,t.slots]
    exact ⟨.inl (.inl (.inl ⟨wp,wp⟩)),by grind⟩
  refine ⟨pass high t.live o,?_⟩
  intro n lt win
  have play := extract (n:=9) (win.weaken (by omega))
  rw [next_active,aim_open pp,grid_play o] at play
  obtain ⟨v,hv,h⟩ := t.bound wp _ play
  exact h.won t.basic t.two (budget_back o hv)

#print axioms Port.exact

end Cross
end
end UT3.Kernel
