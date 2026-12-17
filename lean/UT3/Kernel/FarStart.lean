import UT3.Kernel.FarRound

/-! Complete the noncentral defence directly on the board. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Far
open Attack

variable {a b c d i j k p q : Sq} {x : Bool} {n : Nat} {U W M : Sites} {v : Profile}
    {e : Grid} {g : Option Sq} {u : Plain}


variable {B : Board}

/-- Once a is blocked and full, every move except bb fails through ply 43.
The statement includes the central case. -/
theorem last_move (ab : a≠b) (s : Sent B a (others a b) b)
    (taken : 13 < charge B a) (leg : (b,k) ∈ B.moves)
    (hx : Force 27 false (B.play true (b,k))) : k=b := by
  by_cases kk : k=b
  · exact kk
  by_cases ka : k=a
  · subst k
    exfalso
    have toll (i : Sq) : 1 ≤ charge (B.play true (b,a)) i ∧
        (i≠b → charge B i ≤ charge (B.play true (b,a)) i) := by
      have x := cost_step leg true i
      have := (s.gap i).1
      simp at x
      split at x <;> grind
    have safe := no_x_win (u:=B.play true (b,a)) fun i => (toll i).1
    have O := no_force_first (n:=13) hx safe
    have eq : erase (track a (others a b) b) b a =
        edge (wheel a b (others a b)) b b := by
      apply grid_eq
      unfold track erase wheel edge others
      grind
    have dead : emptyRow (edge (wheel a b (others a b)) b b) a := by
      unfold emptyRow edge wheel others
      grind
    rw [next_active,grid_play leg,s.layout,eq,aim_empty dead] at O
    obtain ⟨w,⟨l,hl,hit⟩,stop⟩ := last_back (n:=13) ab (by decide) _ O
    apply stop l hl
    intro i hi
    by_cases ib : i=b
    · exact .inl ib
    obtain ⟨lo,high⟩ := hit _ hi
    have := (toll i).2 ib
    have := (s.gap i).1
    right
    exact ⟨⟨by intro e; subst i; omega,ib⟩,by omega⟩
  exact (s.exclude (n:=13) (by simp [others]) (Ne.symm ab) (by simp [others])
    (.inr taken) (by rw [num_others ab]; decide) (by grind) ka leg hx).elim

theorem last (ap : Apart a b) (s : Sent B a (others a b) b)
    (taken : charge B a = 32) (h : Force 28 true B) : False := by
  have safe := no_x_win (u:=B) fun i => Nat.le_trans (by decide : 1 ≤ 2) (s.gap i).1
  obtain ⟨i,k,hi,hg,hx⟩ := force_take (n:=27) h safe
  have leg := (move_iff _ _ _).mpr ⟨hi,hg⟩
  rw [s.active,allows_some] at hi
  subst i
  have eq := last_move ap.1 s (by omega) leg hx
  subst k
  exact rejectBB ap s leg hx

def lineOf (P : Sites) := ∃ l ∈ lines, ∀ i, touches l i → P i

theorem later (ap : Apart a b) (s : Sent B a U j)
    (taken : charge B a = 32) (win : Force (2*n) true B)
    (res : Reserved a b j U) (line : lineOf (expand U j))
    (time : n+size U=21) : False := by
  induction n generalizing j B U with
  | zero =>
    exact no_x_win (u:=B) (fun i => Nat.le_trans (by decide : 1 ≤ 2) (s.gap i).1) win
  | succ n ih =>
    obtain ⟨sub,ja,pj,late⟩ := res
    have ab := ap.1
    by_cases jb : j=b
    · have eq := late jb
      subst j U
      rw [num_others ab] at time
      have : n=13 := by omega
      subst n
      exact last ap s taken win
    have sub' : ∀ i, expand U j i → others a b i := by
      rintro i (h|e)
      · exact sub i h
      subst i
      exact ⟨ja,jb⟩
    have extra : size (expand U j) = size U + 1 := insert_eq pj
    have le := size_mono sub'
    rw [num_others ab] at le
    have pa : ¬ U a := fun h => (sub a h).1 rfl
    obtain ⟨w,fr,h⟩ := s.returnOnly win pa ja pj (by omega) (.inr (by omega)) (by omega)
    obtain ⟨k,ok⟩ := choose_next ab sub'
    obtain ⟨q,p,y,owner⟩ := fr.send h ok.2.1 ok.2.2.1
    have laterLine : lineOf (expand (expand U j) k) := by
      obtain ⟨l,hl,cover⟩ := line
      exact ⟨l,hl,fun i hi => .inl (cover i hi)⟩
    exact ih p (owner laterLine) y ok laterLine (by omega)

theorem triple_route {x y z : Sq} (ap : Apart a b)
    (diff : different x y z) (hx : others a b x) (hy : others a b y) (hz : others a b z)
    (row : (x,y,z) ∈ lines) (fr : Frame B a vacantSet) (h : Force 43 false B) : False := by
  have xy := diff.1
  have xz := diff.2.1
  have yz := diff.2.2
  let F := expand vacantSet x
  let T := expand F y
  have first : ¬vacantSet x := by simp [vacantSet]
  have second : ¬F y := by simp [F,expand,vacantSet,Ne.symm xy]
  have count0 : size vacantSet = 0 := size_none
  have count1 : size F = 1 := (insert_eq (S:=vacantSet) (p:=x) first).trans
    (by rw [count0])
  have count2 : size T = 2 := (insert_eq (S:=F) (p:=y) second).trans (by rw [count1])
  have third : Reserved a b z T := by
    refine ⟨?_,hz.1,?_,fun he => (hz.2 he).elim⟩
    · intro i hi
      unfold T F expand vacantSet at hi
      grind
    · simp [T,F,expand,vacantSet,Ne.symm xz,Ne.symm yz]
  have line : ∃ l ∈ lines, ∀ i, touches l i → expand T z i := by
    refine ⟨(x,y,z),row,?_⟩
    simp [touches,T,F,expand]
  obtain ⟨w1,s1,h1,_⟩ := fr.send (n:=21) h hx.1 first
  obtain ⟨w2,s2,h2⟩ := s1.must (n:=20) h1 (by simp [vacantSet]) hx.1 first
    (by omega) (by omega)
  obtain ⟨w3,s3,h3,_⟩ := s2.send (n:=20) h2 hy.1 second
  have nf : ¬F a := by simp [F,expand,vacantSet,Ne.symm hx.1]
  obtain ⟨w4,s4,h4⟩ := s3.must (n:=19) h3 nf hy.1 second
    (by change size F ≤ 1; omega) (by change 19 + size F ≤ 20; omega)
  obtain ⟨w5,s5,h5,claim⟩ := s4.send (n:=19) h4 hz.1 third.2.2.1
  exact later (n:=19) ap s5 (claim line) h5 third line (by change 19 + size T = 21; omega)


theorem double_start (ne : a≠4) (fr : Frame B a vacantSet) : ¬Force 43 false B := by
  have choose : ∀ i : Sq, i≠4 → ∃ t : Sq, Apart i t ∧
      ((others i t 0 ∧ others i t 1 ∧ others i t 2) ∨
       (others i t 3 ∧ others i t 4 ∧ others i t 5) ∨
       (others i t 6 ∧ others i t 7 ∧ others i t 8)) := by
    unfold Apart others touches
    decide +kernel
  obtain ⟨b,ap,x|x|x⟩ := choose a ne
  · exact triple_route ap (by simp [different]) x.1 x.2.1 x.2.2 (by simp [lines]) fr
  · exact triple_route ap (by simp [different]) x.1 x.2.1 x.2.2 (by simp [lines]) fr
  · exact triple_route ap (by simp [different]) x.1 x.2.1 x.2.2 (by simp [lines]) fr

theorem opening_legal (a b : Sq) : (a,b) ∈ empty.moves := by
  rw [move_iff,empty_grid]
  exact ⟨Or.inl rfl,trivial⟩

theorem initial_pay (a b : Sq) : Spaced (empty.play true (a,b)) a vacantSet := by
  intro k
  have step := cost_step (opening_legal a b) true k
  rw [empty_charge] at step
  simp at step
  by_cases e : k=a <;> simp [e] at step ⊢ <;> omega

theorem initial_frame (a : Sq) : Frame (empty.play true (a,a)) a vacantSet := by
  refine ⟨?_,next_active empty true a a,initial_pay a a,by simp [vacantSet]⟩
  rw [grid_play (opening_legal a a),empty_grid]
  apply grid_eq
  simp [blankNet,erase,freeGrid,vacantSet]

theorem exclude_first (m : Move) (ne : m≠(4,4)) : ¬Force 43 false (empty.play true m) := by
  obtain ⟨i,j⟩ := m
  by_cases ij : i=j
  · subst j
    exact double_start (by grind) (initial_frame i)
  apply conflict (n:=21) (a:=i) (b:=j)
  · rw [next_active,grid_play (opening_legal i j),empty_grid]
    exact offdiag ij (by decide)
  · exact fun k => Nat.le_trans (by decide : 1≤2) (initial_pay i j k).1
  exact fun k _ => (initial_pay i j k).1

end Far

/-- Only the central double preserves the 43-ply bound, among all 81 openings. -/
theorem unique_first (m : Move) : Can 42 false (start.play true m) ↔ m=(4,4) := by
  constructor
  · intro play
    apply Classical.byContradiction
    intro bad
    have leg : m ∈ empty.moves := Far.opening_legal _ _
    apply Far.exclude_first m bad
    apply Force.mono
    rw [plain_equiv,view_play leg,view_start]
    exact play
  · rintro rfl
    exact Attack.begin44

#print axioms unique_first
end
end UT3.Kernel
