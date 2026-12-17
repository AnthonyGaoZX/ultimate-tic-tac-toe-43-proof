import Triples.Frame

namespace Triples
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000

variable {Sq : Type} [Table Sq]
local notation "Sites" => SetV Sq
local notation "Profile" => ProfileV Sq
local notation "Grid" => GridV Sq
local notation "Goal" => GoalV Sq
local notation "Line" => Triple Sq
local notation "lines" => (Table.lines (V:=Sq))
local notation "Dim" => (Table.extra (V:=Sq) + 4)

local notation "Board" => Position Sq
local notation "Limit" => (4 * Dim + 20)

variable {u : Position Sq} {n h : Nat} {a b j k : Sq} {P : SetV Sq}

theorem Sent.last (s : Sent u a (others a b) b) (ab : a≠b)
    (endgame : EndMode a b h) (taken : charge u a = Limit)
    (win : Force (2*(Dim+2+h)) true u) : False := by
  let n := Dim+1+h
  have upper := endgame.1
  have safe := no_x_win (u:=u) fun i => Nat.le_trans (by decide : 1 ≤ 2) (s.gap i).1
  rw [show 2*(Dim+2+h) = 2*n+1+1 by unfold n; omega] at win
  obtain ⟨i,k,allow,arc,force⟩ := force_take win safe
  have leg : u.moves (i,k) := ⟨allow,arc⟩
  rw [s.active,allows_some] at allow
  subst i
  have Z := num_others ab
  let w := u.play true (b,k)
  have toll (i : Sq) : 2 ≤ charge w i ∧ (i≠b → charge u i ≤ charge w i) := by
    have q := cost_step leg true i
    have base := (s.gap i).1
    unfold w
    by_cases ib : i=b
    · subst i
      have z := (s.gap b).2 (Ne.symm ab) (by simp [others])
      simp at q ⊢
      omega
    · simp [ib] at q
      omega
  have small (i) : 1 ≤ charge w i := Nat.le_trans (by decide : 1 ≤ 2) (toll i).1
  by_cases kb : k=b
  · subst k
    have shape : grid (u.play true (b,b)) = circle a b (others a b) := by
      rw [grid_play leg,s.layout]
      apply grid_eq
      unfold track erase circle wheel edge others
      grind
    have stage : Stage (u.play true (b,b)) a b (others a b) := by
      refine ⟨shape,next_active _ _ _ _,small,?_,(toll b).1,fun i _ => (toll i).1⟩
      have q := (toll a).2 ab
      have v := charge_top (u.play true (b,b)) a
      unfold w at q
      omega
    exact stage.guard ab endgame (fun _ t => t) force (by unfold n; omega)
  by_cases ka : k=a
  · subst k
    have O := no_force_first force (no_x_win small)
    have eq : erase (track a (others a b) b) b a = edge (wheel a b (others a b)) b b := by
      apply grid_eq
      unfold track erase wheel edge others
      grind
    have dead : emptyRow (edge (wheel a b (others a b)) b b) a := by
      unfold emptyRow edge wheel others
      grind
    rw [next_active,grid_play leg,s.layout,eq,aim_empty dead] at O
    obtain ⟨v,⟨l,hl,need⟩,ok⟩ := last_back (n:=n) ab (by unfold n; omega) _ O
    apply ok l hl
    intro i hi
    by_cases ib : i=b
    · exact .inl ib
    have high := need i hi
    have q := (toll i).1
    have ia : i≠a := by
      intro same
      subst i
      have r := (toll a).2 ab
      unfold w at r
      unfold n at high
      omega
    exact .inr ⟨⟨ia,ib⟩,Nat.le_trans q high.1⟩
  exact s.exclude (by simp [others]) (Ne.symm ab) (by simp [others])
    (.inr (by unfold n; omega)) (by unfold n; omega) (by grind) ka leg force

theorem later (ab : a≠b) (endgame : EndMode a b h)
    (s : Sent u a P j) (taken : charge u a = Limit)
    (win : Force (2*n) true u) (res : Reserved a b j P)
    (line : HitLine (expand P j)) (time : n+size P=2*Dim+3+h) : False := by
  induction n generalizing j u P with
  | zero =>
    exact no_x_win (u:=u) (fun i => Nat.le_trans (by decide : 1 ≤ 2) (s.gap i).1) win
  | succ n ih =>
    have bound := endgame.1
    obtain ⟨sub,ja,pj,late⟩ := res
    by_cases jb : j=b
    · have eq := late jb
      subst j P
      rw [num_others ab] at time
      rw [show n+1=Dim+2+h by omega] at win
      exact s.last ab endgame taken win
    have sub' : ∀ i, expand P j i → others a b i := by
      rintro i (q|e)
      · exact sub i q
      subst i
      exact ⟨ja,jb⟩
    have extra : size (expand P j) = size P + 1 := insert_eq pj
    have le := size_mono sub'
    rw [num_others ab] at le
    have pa : ¬ P a := fun q => (sub a q).1 rfl
    obtain ⟨w,fr,go⟩ := s.returnOnly win pa ja pj (by omega) (.inr (by omega)) (by omega)
    obtain ⟨k,ok⟩ := choose_next ab sub'
    obtain ⟨q,p,y,owner⟩ := fr.send go ok.2.1 ok.2.2.1
    have laterLine : HitLine (expand (expand P j) k) := by
      obtain ⟨l,hl,cover⟩ := line
      exact ⟨l,hl,fun i hi => .inl (cover i hi)⟩
    exact ih p (owner laterLine) y ok laterLine (by omega)
def vacantSetV (V : Type) : SetV V := fun _ => False

local notation "vacantSet" => (vacantSetV Sq)

theorem triple_route {x y z : Sq} (ab : a≠b) (mode : EndMode a b h)
    (diff : different x y z) (hx : others a b x) (hy : others a b y) (hz : others a b z)
    (row : (x,y,z) ∈ lines) (fr : Frame u a vacantSet) (win : Force (2*(2*Dim+3+h)+1) false u) : False := by
  have enough := mode.1
  have xy := diff.1
  have xz := diff.2.1
  have yz := diff.2.2
  let F := expand vacantSet x
  let T := expand F y
  have first : ¬vacantSet x := by simp [vacantSetV]
  have second : ¬F y := by simp [F,expand,vacantSetV,Ne.symm xy]
  have count0 : size vacantSet = 0 := size_none
  have count1 : size F = 1 := (insert_eq (S:=vacantSet) (p:=x) first).trans
    (by rw [count0])
  have count2 : size T = 2 := (insert_eq (S:=F) (p:=y) second).trans (by rw [count1])
  have third : Reserved a b z T := by
    refine ⟨?_,hz.1,?_,fun he => (hz.2 he).elim⟩
    · intro i hi
      unfold T F expand vacantSetV at hi
      grind
    · simp [T,F,expand,vacantSetV,Ne.symm xz,Ne.symm yz]
  have line : ∃ l ∈ lines, ∀ i, touches l i → expand T z i := by
    refine ⟨(x,y,z),row,?_⟩
    simp [touches,T,F,expand]
  obtain ⟨w1,s1,h1,_⟩ := fr.send (n:=2*Dim+3+h) win hx.1 first
  rw [show (2*Dim+3+h)=(2*Dim+2+h+1) by omega] at h1
  obtain ⟨w2,s2,h2⟩ := s1.must (n:=2*Dim+2+h) h1 (by simp [vacantSetV]) hx.1 first
    (by omega) (by omega)
  obtain ⟨w3,s3,h3,_⟩ := s2.send (n:=2*Dim+2+h) h2 hy.1 second
  have nf : ¬F a := by simp [F,expand,vacantSetV,Ne.symm hx.1]
  rw [show (2*Dim+2+h)=(2*Dim+1+h+1) by omega] at h3
  obtain ⟨w4,s4,h4⟩ := s3.must (n:=2*Dim+1+h) h3 nf hy.1 second
    (by change size F ≤ 1; omega) (by change (2*Dim+1+h) + size F ≤ 3*Dim+3; omega)
  obtain ⟨w5,s5,h5,claim⟩ := s4.send (n:=2*Dim+1+h) h4 hz.1 third.2.2.1
  exact later ab mode s5 (claim line) h5 third line (by change (2*Dim+1+h)+size T=2*Dim+3+h; omega)


theorem empty_grid : grid (empty : Board) = freeGrid := by
  apply grid_eq
  simp [grid,empty,freeGrid]

theorem opening_legal (a b : Sq) : (empty : Board).moves (a,b) :=
  ⟨.inl rfl,by rw [empty_grid]; trivial⟩

theorem initial_pay (a b : Sq) : Spaced (empty.play true (a,b)) a vacantSet := by
  intro k
  have step := cost_step (opening_legal a b) true k
  rw [empty_charge] at step
  simp at step
  by_cases e : k=a <;> simp [e] at step ⊢ <;> omega

theorem initial_frame (a : Sq) : Frame (empty.play true (a,a)) a vacantSet := by
  refine ⟨?_,next_active empty true a a,initial_pay a a,by simp [vacantSetV]⟩
  rw [grid_play (opening_legal a a),empty_grid]
  apply grid_eq
  simp [blankNet,erase,freeGrid,vacantSetV]

theorem non_double (ab : a≠b) :
    ¬ Force (2*(3*Dim+4)+1) false (empty.play true (a,b)) := by
  apply conflict (n:=3*Dim+4) (a:=a) (b:=b)
  · rw [next_active,grid_play (opening_legal a b),empty_grid]
    exact offdiag ab (by omega)
  · exact fun k => Nat.le_trans (by decide : 1≤2) (initial_pay a b k).1
  exact fun k hk => (initial_pay a b k).2 hk.1 (by simp [vacantSetV])

theorem delay (ab : a≠b) (mode : EndMode a b h)
    (line : HitLine (others a b)) :
    ¬ Force (2*(2*Dim+3+h)+1) false (empty.play true (a,a)) := by
  obtain ⟨⟨x,y,z⟩,ok,hits⟩ := line
  obtain ⟨hx,hy,hz⟩ := (touch_three _).mp hits
  exact triple_route ab mode (Table.three _ ok) hx hy hz ok (initial_frame a)

end
end Triples
