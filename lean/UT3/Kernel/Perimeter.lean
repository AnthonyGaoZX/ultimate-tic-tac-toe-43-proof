import UT3.Kernel.Corner

/-! Six O exits without a line miss exactly two opposite corners. Five miss no two opposite edge midpoints. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Center
open Prefix

variable {a b c d f i j k p q r : Sq} {m n : Nat} {T I W P M U S D : Sites} {v : Profile}
    {e w : Grid} {g : Option Sq} {B : Goal} {u : Board} {path : List Sq}


theorem opposite_pair : ∀ i j : Sq, Stops 4 i j → i.val+j.val=8 := by
  unfold Stops touches
  decide +kernel

set_option maxHeartbeats 1800000 in
theorem atMostThree : ∀ b k h : Sq, b.val+k.val=8 →
    (∀ l∈lines, touches l 4 ∨ touches l b ∨ touches l k ∨ touches l h) → Stops 4 b k := by
  unfold Stops touches
  decide +kernel

theorem opp (ne : b≠4) : ∃ k, through 4 b k ∧ b.val+k.val=8 := by
  have all : ∀ b : Sq, b≠4 → ∃ k, through 4 b k ∧ b.val+k.val=8 := by
    unfold through touches
    decide +kernel
  exact all b ne

theorem perimeter (line : ¬Far.lineOf P) (l : Line) (hl : l∈lines) :
    touches l 4 ∨ ∃ i, i≠4 ∧ ¬P i ∧ touches l i := by
  apply Classical.byContradiction
  intro no
  apply line
  refine ⟨l,hl,fun i hi => ?_⟩
  exact Classical.byContradiction fun ni => no (.inr ⟨i,fun h => no (.inl (h ▸ hi)),ni,hi⟩)

theorem miss_pair (pa : ¬P 4) (kk : ¬P k) (line : ¬Far.lineOf P) (large : 6 ≤ size P)
    (col : through 4 b k) (eq : b.val+k.val=8) : ¬ P b ∧ Stops 4 b k := by
  have k4 := col.2.1
  let W := fun i => ¬P i ∧ i≠4
  have co := complement P
  have four := drop_eq (S:=fun i => ¬P i) pa
  have sizeK := Attack.drop (A:=W) (k:=k) ⟨kk,k4⟩
  have one : size (without W k) ≤ 1 := by unfold W at *;omega
  have meet : ∃ i, ¬P i ∧ Stops 4 i k := by
    by_cases pos : 0 < size (without W k)
    · obtain ⟨i,hi⟩ := pick pos
      refine ⟨i,hi.1.1,?_⟩
      intro l hl
      rcases perimeter line l hl with h|⟨j,hj,mj,t⟩
      · exact .inl h
      by_cases jk : j=k
      · exact .inr (.inr (jk ▸ t))
      have ji := small_iff.mp one j i ⟨⟨mj,hj⟩,jk⟩ hi
      exact .inr (.inl (ji ▸ t))
    refine ⟨k,kk,?_⟩
    intro l hl
    rcases perimeter line l hl with h|⟨j,hj,mj,t⟩
    · exact .inl h
    have jk : j=k := Classical.byContradiction fun ne =>
      pos (size_pos (p:=j) ⟨⟨mj,hj⟩,ne⟩)
    exact .inr (.inr (jk ▸ t))
  obtain ⟨i,hi,hits⟩ := meet
  have := opposite_pair i k hits
  have ib : i=b := Fin.ext (by omega)
  exact ib ▸ And.intro hi hits

theorem miss_three (pa : ¬P 4) (kb : ¬P b) (kk : ¬P k) (line : ¬Far.lineOf P)
    (large : 5 ≤ size P) (col : through 4 b k) (eq : b.val+k.val=8) : Stops 4 b k := by
  have k4 := col.2.1
  have b4 := Ne.symm col.1
  let W := fun i => ¬P i ∧ i≠4
  have co := complement P
  have four := drop_eq (S:=fun i => ¬P i) pa
  have sizeK := Attack.drop (A:=W) (k:=k) ⟨kk,k4⟩
  have sizeB := Attack.drop (A:=without W k) (k:=b) ⟨⟨kb,b4⟩,Ne.symm col.2.2.1⟩
  let R := without (without W k) b
  have one : size R ≤ 1 := by unfold R;unfold W at *;omega
  obtain ⟨i,hit⟩ : ∃ i, ∀ j, R j → j=i := by
    by_cases pos : 0<size R
    · obtain ⟨i,hi⟩ := pick pos
      exact ⟨i,fun j hj => small_iff.mp one _ _ hj hi⟩
    exact ⟨4,fun j hj => (pos (size_pos hj)).elim⟩
  apply atMostThree _ _ i eq
  intro l hl
  rcases perimeter line l hl with h|⟨j,hj,mj,t⟩
  · exact .inl h
  by_cases jk : j=k
  · exact .inr (.inr (.inl (jk ▸ t)))
  by_cases jb : j=b
  · exact .inr (.inl (jb ▸ t))
  have ji := hit j ⟨⟨⟨mj,hj⟩,jk⟩,jb⟩
  exact .inr (.inr (.inr (ji ▸ t)))

theorem handled (s : Sent u 4 P j) (pa : ¬P 4) (pj : ¬P j) (ja : j≠4)
    (small : size P≤5) (nl : ¬Far.lineOf (expand P j)) (ne : b≠4)
    (leg : (j,b) ∈ u.moves) (limit : n+size P≤20)
    (cover : size P=5 ∨ size P=4 ∧ ¬P b ∨
      ∀ k, through 4 b k → P k ∨ k=j ∨ ¬P b ∧ Stops 4 b k) :
    ¬ Force (2*n+1) false (u.play true (j,b)) := by
  obtain ⟨well,low⟩ := real_wrong s ja pj leg
  have ab := Ne.symm ne
  by_cases jb : j=b
  · subst j
    apply well.quiet (Nat.le_trans (by decide : 1≤2) low)
    rw [next_active,grid_play leg,s.layout]
    exact self ab pa pj (by omega) limit
  obtain ⟨k,col,eq⟩ := opp ne
  by_cases seen : P k ∨ k=j
  · apply well.noO
    rw [next_active,grid_play leg,s.layout]
    exact earlyKey ab pa pj ja jb col seen small limit
  have more : size (expand P j) = size P + 1 := insert_eq pj
  have full : ¬expand P j 4 := by unfold expand;grind
  obtain ⟨pb,stop⟩ : ¬P b ∧ Stops 4 b k := by
    rcases cover with five|⟨four,pb⟩|ok
    · obtain ⟨nb,stop⟩ := miss_pair full (show ¬expand P j k from seen) nl (by omega) col eq
      exact ⟨fun m => nb (.inl m),stop⟩
    · exact ⟨pb,miss_three full (by unfold expand;grind) seen nl (by omega) col eq⟩
    have := ok k col
    grind
  exact fresh s ab pa pj ja jb pb col (by grind) stop leg limit

theorem response13 (nd : path.Nodup) (nc : 4∉path) (len : path.length=5)
    (j4 : j≠4) (freshj : j∉path) : ∀ b : Sq,
      ((j,b) ∈ (beforeX path j).moves ∧ Force 30 false ((beforeX path j).play true (j,b))) ↔
      b=4 := by
  obtain ⟨fr,num⟩ := path_standard nd nc
  have nj : ¬used path j := freshj
  obtain ⟨_,s,_,leg⟩ := playO fr j4 nj
  intro b
  constructor
  · rintro ⟨_,win⟩
    apply Classical.byContradiction
    intro bad
    by_cases line : Far.lineOf (expand (used path) j)
    · have h := (only (n:=15) (k:=b) fr j4 nj (by omega) (by omega) (.inr (.inl line))).mp win
      rw [ite_eq_right (show size (used path) ≠ 7 by omega)] at h
      exact bad h
    exact handled s fr.launch.miss4 nj j4 (by omega) line bad (leg b)
      (by omega) (.inl (by omega)) (Force.mono (n:=2*15) win)
  rintro rfl
  have high := upperMove (n:=15) fr j4 nj (by omega) (by omega)
  rw [ite_eq_right (show size (used path) ≠ 7 by omega)] at high
  exact ⟨leg 4,high⟩

#print axioms response13
#print axioms handled

end Center
end
end UT3.Kernel
