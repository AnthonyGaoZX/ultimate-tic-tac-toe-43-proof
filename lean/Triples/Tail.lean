import Triples.LastChoice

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

def Apart (a b : Sq) := ∀ l ∈ lines, ¬(touches l a ∧ touches l b)
def EndMode (a b : Sq) (h : Nat) :=
  h ≤ Dim+1 ∧ ((h ≤ Dim ∧ Rooted a b h) ∨ Apart a b)

variable {a b i j k c : Sq} {u : Position Sq} {U : SetV Sq} {n h : Nat}

theorem apart_cost (apart : Apart a b) (ok : 1 ≤ charge u i)
    (marks : ∀ j, u.mark true i j → j=a ∨ j=b) : 2 ≤ charge u i := by
  by_cases owned : u.owner true i
  · simp [charge,owned] at ok
  rw [charge,ite_eq_right owned]
  split
  · omega
  apply Nat.le_of_not_gt
  intro low
  obtain ⟨l,hl,cap⟩ := fee_ready (S:=u.mark true i) (by omega)
  have diff := Table.three _ hl
  have no := apart l hl
  unfold touches at no
  unfold different at diff
  have m1 := marks l.1
  have m2 := marks l.2.1
  have m3 := marks l.2.2
  unfold missing bit at cap
  split at cap <;> split at cap <;> split at cap <;> grind

structure Stage (u : Board) (a b : Sq) (U : Sites) : Prop where
  layout : grid u = circle a b U
  active : u.active = aim (grid u) b
  safe : ∀ i, 1 ≤ charge u i
  blocked : charge u a = Limit
  hub : 2 ≤ charge u b
  fresh : ∀ i, U i → 2 ≤ charge u i

theorem Stage.finish (s : Stage u a b U) (ab : a≠b) (mode : EndMode a b h)
    (done : ∀ i, ¬U i) (win : Force (2*h+1) false u) : False := by
  have play := no_force_first win (no_x_win s.safe)
  rw [s.active,s.layout] at play
  have tail := play.here (q:=b) (r:=a) (Or.inr ⟨rfl,rfl⟩)
  have eq : erase (circle a b U) b a = clique (others a b) := by
    apply grid_eq
    unfold erase circle edge wheel clique others
    grind
  have dead : emptyRow (clique (others a b)) a := by simp [emptyRow,clique,others]
  rw [eq,aim_empty dead] at tail
  have num := num_others ab
  obtain ⟨limit,⟨le,root⟩|apart⟩ := mode
  · have ba : grid u b a := by rw [s.layout]; exact .inr ⟨rfl,rfl⟩
    have legal : u.moves (b,a) := ⟨.inr (s.active.trans (aim_open ba)),ba⟩
    have next := force_send win (no_x_win s.safe) legal.1 ba
    have layout : grid (u.play false (b,a)) = clique (others a b) := by
      rw [grid_play',s.layout,eq]
    have safe (x : Sq) : 1 ≤ charge (u.play false (b,a)) x :=
      Nat.le_trans (s.safe x) (by simpa using cost_step legal false x)
    exact last_choice root (by omega) layout safe next
  obtain ⟨v,⟨l,hl,paid⟩,p,ok⟩ := (ample_clique num (by omega : h ≤ Dim+1)).spread _ tail
  have inside : ∀ i, touches l i → i=b := by
    intro i hi
    apply Classical.byContradiction
    intro ne
    have one := (ok i (by simp)).1
    have q := (paid i hi).1
    have high : 2 ≤ charge u i := by
      by_cases ia : i=a
      · subst i
        rw [s.blocked]
        omega
      apply apart_cost apart (s.safe i)
      intro j mark
      by_cases ja : j=a
      · exact .inl ja
      by_cases jb : j=b
      · exact .inr jb
      have arc : grid u i j := by
        rw [s.layout]
        exact .inl (.inl ⟨⟨ia,ne⟩,ja,jb⟩)
      exact (arc.1 mark).elim
    omega
  exact noLine.pair a b l hl fun i hi => .inr (inside i hi)

theorem Stage.send (s : Stage u a b U) (win : Force (2*(n+1)+1) false u)
    (uk : U k) (kb : k≠b) :
    ∃ w, grid w = erase (circle a b U) b k ∧ w.active=some k ∧
      (∀ i, charge u i ≤ charge w i) ∧ Force (2*(n+1)) true w := by
  have bk : grid u b k := by rw [s.layout]; exact .inl (.inr (.inl ⟨rfl,uk⟩))
  have go := force_send win (no_x_win s.safe) (.inr (s.active.trans (aim_open bk))) bk
  let w := u.play false (b,k)
  have eq : grid w = erase (circle a b U) b k := by
    unfold w
    rw [grid_play',s.layout]
  refine ⟨w,eq,?_,?_,go⟩
  · rw [show w = _ from rfl,next_active,eq]
    exact aim_open (j:=b) ⟨.inl (.inr (.inr ⟨rfl,uk⟩)),by grind⟩
  · intro i
    simpa [w] using cost_step (u:=u) (i:=b) (j:=k)
      ⟨.inr (s.active.trans (aim_open bk)),bk⟩ false i

theorem charge_top (u : Board) (k : Sq) : charge u k ≤ Limit := by
  have := fee_small (u.mark true k)
  unfold charge
  split <;> (try split) <;> omega

theorem Stage.guard (ab : a≠b) (mode : EndMode a b h)
    (s : Stage u a b U) (sub : ∀ i, U i → others a b i)
    (win : Force (2*n+1) false u) (time : n=h+size U) : False := by
  induction n generalizing U u with
  | zero =>
    have done : ∀ i, ¬U i := fun i hi => by have := size_pos hi; omega
    have : h=0 := by omega
    subst h
    exact s.finish ab mode done win
  | succ n ih =>
    by_cases present : 0 < size U
    · obtain ⟨k,uk⟩ := pick present
      have ka := (sub k uk).1
      have kb := (sub k uk).2
      obtain ⟨w,layout,active,cost,force⟩ := s.send win uk kb
      have safe (i : Sq) : 1 ≤ charge w i := Nat.le_trans (s.safe i) (cost i)
      rw [Nat.mul_succ] at force
      obtain ⟨i,c,hi,hc,go⟩ := force_take force (no_x_win safe)
      rw [active,allows_some] at hi
      subst i
      have leg : w.moves (k,c) := ⟨by simp [active],hc⟩
      have pay (i : Sq) := cost_step leg true i
      have high : 2 ≤ charge w k := Nat.le_trans (s.fresh k uk) (cost k)
      let z := w.play true (k,c)
      have protect (i : Sq) : 1 ≤ charge z i := by
        have target := pay i
        have := safe i
        unfold z
        by_cases e : i=k
        · subst i; simp at target; omega
        · simp [e] at target; omega
      by_cases cb : c=b
      · subst c
        have next : Stage (w.play true (k,b)) a b (without U k) := by
          refine ⟨?_,next_active _ _ _ _,protect,?_,?_,?_⟩
          · rw [grid_play',layout,erase_loop ab sub uk]
          · have aux := pay a
            simp [Ne.symm ka] at aux
            have := s.blocked
            have := cost a
            have := charge_top (w.play true (k,b)) a
            omega
          · have aux := pay b
            simp [Ne.symm kb] at aux
            exact Nat.le_trans s.hub (Nat.le_trans (cost _) aux)
          · intro i hi
            have aux := pay i
            simp [hi.2] at aux
            exact Nat.le_trans (s.fresh _ hi.1) (Nat.le_trans (cost _) aux)
        have eq := drop_eq uk
        exact ih next (fun i hi => sub i hi.1) go (by unfold without; omega)
      have ac : a≠c := by
        rw [layout] at hc
        unfold erase circle edge wheel others at hc
        grind
      have after := no_force_first go (no_x_win protect)
      have replies : Replies n (grid z) z.active (shift (Budget w (n+1)) k) := by
        refine ⟨fun he => budget_pull leg (after.1 he),?_⟩
        exact fun i j f g => (after.2 i j f g).mono (fun v hv => budget_pull leg hv)
      unfold z at replies
      rw [next_active,grid_play',layout] at replies
      have upper := mode.1
      have enough : n ≤ Dim+size U := by omega
      obtain ⟨v,⟨l,hl,req⟩,ok⟩ := change_course ⟨ab,ac,Ne.symm cb⟩ sub uk enough replies
      apply ok l hl
      intro i touch
      have q := (req i touch).1
      have r := (req i touch).2
      have original := cost i
      by_cases ib : i=b
      · subst i
        exact .inl ⟨rfl,Nat.le_trans s.hub (Nat.le_trans original q)⟩
      have ia : i≠a := by
        intro same
        subst i
        have := s.blocked
        have lim : size U ≤ Dim+1 :=
          Nat.le_trans (size_mono sub) (Nat.le_of_eq (num_others ab))
        omega
      exact .inr ⟨⟨ia,ib⟩,Nat.le_trans (safe i) q,
        fun ui => Nat.le_trans (s.fresh _ ui) (Nat.le_trans original q)⟩
    · have done : ∀ i, ¬U i := fun i hi => present (size_pos hi)
      rw [show n+1=h by omega] at win
      exact s.finish ab mode done win

end
end Triples
