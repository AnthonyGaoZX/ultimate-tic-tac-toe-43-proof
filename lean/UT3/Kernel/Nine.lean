import UT3.Kernel.FirstSpokes

/-! Nine X moves in the clique with three spokes. No matched pair can be repeated together. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Ring
open Rim

variable {a b c f g h i j k p q r t x y z : Sq} {m n : Nat} {Z U W S T R : Sites} {v d : Profile}
    {e w F : Grid} {P : Goal}


theorem Ending.wheel9 {G : Grid} (goal : Ending (others a b) U b F)
    (s : Matching (others a b) U b G) (ab : a≠b) (time : n≤9) :
    Secure n (wheel a b U) none (Two b (others a b) F) := by
  intro B play
  have X := longer play time
  rcases X.open with stop|⟨i,j,_,ij,rest⟩
  · exact ⟨nilV,stop,Two.stop goal.notB⟩
  have here : Race 9 (wheel a b U) (some i) B := .inr ⟨i,j,by simp,ij,rest⟩
  by_cases ib : i=b
  · subst i
    have nb : ¬U b := fun t => s.nb (s.sub _ t)
    have body : wheel a b U b = U := by funext p; simp [wheel,others,nb]
    have mirror : ∀ i, wheel a b U b i ↔ wheel a b U i b := by unfold wheel; grind
    have no : ¬wheel a b U b b := by rw [body];exact nb
    rw [←aim_open ij] at here
    rcases lock no mirror here with ⟨v,hv,alone⟩|⟨_,tail⟩
    · exact ⟨v,hv,b,b,goal.notB _,fun r rb => by rw [alone r rb];omega⟩
    have stripB : strip (wheel a b U) b = clique (others a b) := by
      apply grid_eq
      unfold strip wheel clique others
      grind
    rw [stripB,body,s.three] at tail
    obtain ⟨v,hv,i,cap⟩ := (ample_clique (n:=6) s.seven (by decide)).spread _ tail
    refine ⟨inc b 3 v,hv,i,b,goal.notB _,?_⟩
    intro r rb
    rw [inc_other rb]
    obtain ⟨limit,out⟩ := cap r (by simp)
    by_cases ri : r=i
    · rw [bit_true ri];omega
    by_cases zr : others a b r
    · rw [bit_true zr];omega
    rw [out ri zr];omega
  have zi : others a b i := by have := s.sub; unfold wheel at ij;grind
  have ready : Early (wheel a b U) (others a b) U (without (others a b) i) i := by
    intro ui _
    refine ⟨?_,fun p q zp zq => .inl ⟨zp,zq⟩⟩
    intro q zq nt
    unfold without at nt
    grind
  have proof := (start ab s zi).busy s (Ledger.first s) goal ready (n:=9)
    (by have := Attack.drop zi;have := s.seven;omega) B here
  rw [restore zi] at proof
  exact proof

theorem Matching.wheel9 (s : Matching (others a b) U b F) (ab : a≠b) (time : n≤9) :
    Secure n (wheel a b U) none (Two b (others a b) F) :=
  s.ending.wheel9 s ab time

end Ring
end
end UT3.Kernel
