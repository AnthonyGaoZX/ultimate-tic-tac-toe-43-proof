import UT3.Kernel.Rays

/-! If X can have captured b without touching its three protected spots, the remaining outlets are on the other perimeter line. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Stripe
open Rim Ring

variable {a b c f g h i j k p q r t x y z : Sq} {m n : Nat} {Z U W S T R : Sites} {v d : Profile}
    {e w F : Grid} {P : Goal}


variable {l m' : Line}

theorem lineCount : ∀ l ∈ lines, size (touches l) = 3 := by simp [lines,size,tally,touches]

set_option maxHeartbeats 3000000 in
theorem columns : ∀ b k : Sq, b≠4 → b.val+k.val=8 →
    ∀ l ∈ lines, (∀ i, touches l i → outer 4 b k i) →
      ∃ m ∈ lines, ∀ i, touches m i ↔ outer 4 b k i ∧ ¬touches l i := by
  unfold touches outer others
  decide +kernel

theorem degree (ck : T k) (a b : Sq) :
    ∀ i, size (danger a b k T i) ≤ 2 := by
  intro i
  by_cases ik : i=k
  · have sub : size (danger a b k T i) ≤ size (fun j => j=k) := by
      apply size_mono
      unfold danger hot
      grind
    have one : size (fun j => j=k)=1 := bit_unit k
    omega
  have low : size (danger a b k T i) ≤ size (fun j => through a i j ∨ through b i j) :=
    size_mono fun j t => (t.resolve_left (fun r => ik r.1)).2.2
  have := one_third a i
  have := one_third b i
  have := union_bound (through a i) (through b i)
  omega

theorem onLine (valid : l∈lines) (sub : ∀ i, touches l i → outer a b k i)
    (ti : touches l i) (tj : touches l j) : ¬danger a b k T i j := by
  have no : ¬ touches l a := fun q => (sub a q).1.1 rfl
  have noB : ¬ touches l b := fun q => (sub b q).1.2 rfl
  have avoids (p : Sq) (abs : ¬touches l p) : ¬through p i j := by
    rintro ⟨_,_,ji,u,hu,tp,ui,uj⟩
    have eq := one_line l valid u hu _ _ (Ne.symm ji) ti ui tj uj
    exact abs (eq.symm ▸ tp)
  rintro (⟨ik,_⟩|⟨_,_,h⟩)
  · exact (sub _ ti).2 ik
  exact h.elim (avoids _ no) (avoids _ noB)

theorem off (_ck : T k) (valid : l∈lines) (sub : ∀ i, touches l i → outer a b k i)
    (nl : noLine (hot a b T)) : ∃ p, touches l p ∧ ∀ q, ¬danger a b k T p q := by
  have existsP : ∃ p, touches l p ∧ ¬hot a b T p :=
    Classical.byContradiction fun bad => nl l valid fun i t =>
      Classical.byContradiction fun n => bad ⟨i,t,n⟩
  obtain ⟨p,hp,notHot⟩ := existsP
  exact ⟨p,hp,fun q v => v.elim (fun x => (sub _ hp).2 x.1) fun x => notHot x.1⟩

theorem divide (col : through 4 b k) (opp : b.val+k.val=8)
    (ck : T k) (nl : noLine (hot 4 b T))
    (valid : l∈lines) (out : ∀ i, touches l i → outer 4 b k i)
    (sub : ∀ i, U i → outer 4 b k i ∧ ¬touches l i) (three : size U=3) :
    Parallel (others 4 b) U b (danger 4 b k T) := by
  obtain ⟨m,hm,defM⟩ := columns b k (Ne.symm col.1) opp l valid out
  have contained (q) (uq : U q) := (defM q).mpr (sub _ uq)
  have equal (q) (mq : touches m q) : U q := by
    apply Classical.byContradiction
    intro miss
    have bound : size U ≤ size (without (touches m) q) :=
      size_mono fun i u => ⟨contained _ u,by grind⟩
    have := Attack.drop mq
    have := lineCount m hm
    omega
  have back (i) (zi : others 4 b i) (nui : ¬U i) (ik : i≠k) : touches l i :=
    Classical.byContradiction fun miss => nui (equal _ ((defM i).mpr ⟨⟨zi,ik⟩,miss⟩))
  have outM (q) (m : touches m q) := ((defM _).mp m).1
  refine Parallel.fromParts ?_ (fun i j ui uj => onLine hm outM (contained _ ui) (contained _ uj))
    (num_others col.1) three (by simp [others]) (fun i t => (sub i t).1.1)
    (symDanger _ _ _ _) (degree ck _ _) ?_ ?_
  · intro i j zi zj ni nj ne link
    obtain ⟨hi,hj,_⟩ := link.resolve_left (by grind)
    have ik : i≠k := fun eq => hi.2 (eq.symm ▸ ck)
    have jk : j≠k := fun eq => hj.2 (eq.symm ▸ ck)
    exact onLine valid out (back _ zi ni ik) (back _ zj nj jk) link
  · have kb := col.2.2.1
    unfold danger hot others
    grind
  obtain ⟨p,mp,coldp⟩ := off ck hm outM nl
  obtain ⟨q,lq,coldq⟩ := off ck valid out nl
  have away := ((defM p).mp mp).2
  exact ⟨p,q,equal _ mp,(out _ lq).1,by grind,coldp,coldq⟩

#print axioms divide

end Stripe
end
end UT3.Kernel
