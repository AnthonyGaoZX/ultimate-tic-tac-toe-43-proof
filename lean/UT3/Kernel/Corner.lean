import UT3.Kernel.Barricade

/-! Hold back the last return at the opposite corner. Other last returns are harmless. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Center
open Prefix

variable {a b c d f i j k p q r : Sq} {m n : Nat} {T I W P M U S D : Sites} {v : Profile}
    {e w : Grid} {g : Option Sq} {B : Goal} {u : Board} {path : List Sq}

theorem step {g : Sq} (s : Twin e a b f False) (z : others a b c)
    (used : e f c) (back : e c g) (atG : g=a ∨ g=b)
    (notLast : g=a → 1 < size (fromZ e a b a)) :
    Twin (turn e f c g) a b g False ∧ credit (turn e f c g) a b + 1 = credit e a b := by
  have ca := z.1
  have cb := z.2
  have ab := s.ne
  have atF := s.atF
  have xi := split_bit ab atF
  have go := split_bit ab atG
  have za := count_turn_in (p:=a) atF z back
  have zb := count_turn_in (p:=b) atF z back
  have az := count_turn_out (p:=a) atF z used g atG
  have path := s.path
  have same : turn e f c g a b = e a b := by simp [turn,erase,Ne.symm ca,Ne.symm cb]
  constructor
  · refine ⟨ab,atG,fun h => s.aa h.1.1,fun h => s.bb h.1.1,?_,?_,?_,?_,?_,?_⟩
    · simpa [turn,erase,cb,ca,Ne.symm ca,Ne.symm cb] using s.internal
    · intro k l hk hl
      have := s.free k l hk hl
      unfold others at hk hl
      unfold turn erase
      grind
    · intro k hk
      have hold := s.matchZ k hk
      have ka := hk.1
      have kb := hk.2
      by_cases key : k=c
      · subst k
        rcases atF with u|u <;> rcases atG with v|v <;>
          subst f <;> subst g <;>
          simp [turn,erase,ab,Ne.symm ab,ca,cb,Ne.symm ca,Ne.symm cb,used,back] at hold ⊢ <;>
          omega
      have af : k≠f := by grind
      simp [turn,erase,Ne.symm ca,Ne.symm cb,key,af]
      exact hold
    · omega
    · have := s.left
      by_cases eq : g=a
      · have := notLast eq; omega
      rw [bit_false eq] at za
      omega
    · exact fun h => h.elim
  · unfold credit
    rw [same]
    omega


theorem corner (s : Twin (grid u) a b f False) (act : u.active = some f)
    (done : ¬grid u a b) (col : through a b k) (stop : Stops a b k)
    (well : Sound u a b) (safe : Guard u a b k)
    (limit : n≤credit (grid u) a b) : ¬ Force (2*n) true u := by
  induction n generalizing u f with
  | zero => exact well.over
  | succ n ih =>
    intro win
    rw [Nat.mul_succ] at win
    obtain ⟨i,z,hf,used,next⟩ := force_take win well.over
    rw [act,allows_some] at hf
    subst i
    have x := (move_iff _ _ _).mpr ⟨Or.inr act,used⟩
    have af := s.atF
    have frame := well.move (x:=true) x (fun _ => af)
    have aa := s.aa
    have bb := s.bb
    have ba := s.internal
    have zk : others a b k := ⟨col.2.1,col.2.2.1⟩
    have zOut : others a b z := by unfold others;grind
    let v := u.play true (f,z)
    have ik : f≠k := by unfold others at zk; grind
    have play (q : Sq) (intent : z=k → q=a) (openQ : grid u z q) (hq : q=a ∨ q=b)
        (hu : q=a → 1 < size (fromZ (grid u) a b a)) : False := by
      obtain ⟨new,cost⟩ := step s zOut used openQ hq hu
      have ok : grid v z q := by
        rw [show v = _ from rfl,grid_play x]
        exact ⟨openQ,by unfold others at zOut;grind⟩
      have allow : allows v.active z := Or.inr ((next_active u true f z).trans (aim_open ok))
      have leg := (move_iff _ _ _).mpr ⟨allow,ok⟩
      have goal := force_send next frame.over allow ok
      have newLayout : grid (v.play false (z,q)) = turn (grid u) f z q := by
        rw [grid_play leg]
        unfold v
        rw [grid_play x]
        rfl
      have tight : Twin (grid (v.play false (z,q))) a b q False := by rwa [newLayout]
      have go : (v.play false (z,q)).active = some q := by
        obtain ⟨j,hj⟩ := tight.open
        exact (next_active _ _ _ _).trans (aim_open hj)
      have still := frame.move (x:=false) leg (by simp)
      have clock : n ≤ credit (grid (v.play false (z,q))) a b := by
        rw [newLayout];omega
      by_cases hit : z=k
      · subst z
        have qa : q=a := intent rfl
        have spent : ¬ grid (v.play false (k,q)) k a := by
          rw [newLayout]; unfold turn erase; grind
        apply still.noX _ goal
        rw [go]
        exact clearedKey tight col spent clock
      have empty : ¬grid (v.play false (z,q)) a b := by
        rw [newLayout]; exact fun t => done t.1.1
      exact ih tight go empty still (safe.step stop ik zOut hit x leg) clock goal
    by_cases keyHit : z=k
    · subst z
      by_cases one : size (fromZ (grid u) a b a) ≤ 1
      · have fa : f=a := by
          have pos := size_pos (S:=intoZ (grid u) a b a) (p:=k) ⟨zk,safe.other⟩
          have d := s.path
          rcases af with eq|eq
          · exact eq
          rw [bit_true eq] at d
          omega
        have low : 1≤charge (u.play true (f,k)) b := by
          have gain := cost_step x true b
          have ab := s.ne
          simp [fa, Ne.symm ab] at gain ⊢
          exact Nat.le_trans safe.low gain
        apply frame.quiet low _ next
        rw [next_active,grid_play x]
        exact key s zk used safe.come safe.back done one limit
      exact play a (by simp) safe.come (.inl rfl) (by omega)
    have two : grid u z a → 1 < size (fromZ (grid u) a b a) := by
      intro za
      exact Nat.lt_of_not_ge (fun h => keyHit (small_iff.mp h _ _ ⟨zOut,za⟩ ⟨zk,safe.come⟩))
    rcases s.returnable zOut used with can|can
    · exact play b (by grind) can (.inr rfl) (by have := s.ne;grind)
    exact play a (by simp) can (.inl rfl) (fun _ => two can)

#print axioms corner

theorem doubled (ab : a≠b) (pa : ¬P a) (pj : ¬P j) (ja : j≠a)
    (jb : j≠b) (pb : P b) (col : through a b k) (kj : k≠j)
    (stop : Stops a b k) (well : Sound u a b)
    (ba : digit (u.atF b) a = 2) (bb : digit (u.atF b) b = 2)
    (low : 1 ≤ charge u b)
    (layout : grid u = after a P j b b)
    (act : u.active = aim (grid u) b)
    (limit : n+size P≤20) : ¬Force (2*n) true u := by
  obtain ⟨s,cost⟩ := away_ok (A:=False) ab pa pj ja (by grind) (by simp) (.inr ⟨jb,rfl⟩)
  rw [←layout] at s cost
  obtain ⟨q,hq⟩ := s.open
  rw [aim_open hq] at act
  have ka := col.2.1
  have kb := col.2.2.1
  by_cases done : P k
  · have gone : ¬grid u k a := by rw [layout]; unfold after away track erase; grind
    apply well.noX
    rw [act]
    exact clearedKey s col gone (by omega)
  have closed : ¬grid u a b := by rw [layout]; unfold after away track erase; grind
  apply corner s act closed col stop well _ (by omega)
  refine ⟨low,ba,bb,?_,?_,?_,?_⟩ <;> rw [layout] <;> unfold after away track erase <;> grind

theorem before_double (ab : a≠b) (pa : ¬P a) (pj : ¬P j) (ja : j≠a)
    (jb : j≠b) (pb : ¬P b) (col : through a b k) (kj : k≠j)
    (stop : Stops a b k) (well : Sound u a b)
    (ba : digit (u.atF b) a = 2) (low : 1 ≤ charge u b)
    (layout : grid u = after a P j b a)
    (act : u.active = aim (grid u) a)
    (limit : n+size P≤20) : ¬Force (2*n) true u := by
  induction n generalizing P u with
  | zero => exact well.over
  | succ n ih =>
    intro win
    have can : grid u a b := by rw [layout];unfold after away track erase;grind
    rw [aim_open can] at act
    rw [Nat.mul_succ] at win
    obtain ⟨f,z,hf,used,next⟩ := force_take win well.over
    rw [act,allows_some] at hf
    subst f
    have x := (move_iff _ _ _).mpr ⟨Or.inr act,used⟩
    have sound := well.move (x:=true) x (by simp)
    have allowed : z≠a ∧ z≠j ∧ ¬P z := by
      rw [layout] at used
      unfold after away track erase at used
      grind
    obtain ⟨za,zj,pz⟩ := allowed
    let q := if z=b then b else a
    let v := u.play true (a,z)
    have leg : grid v z q := by
      unfold v
      rw [grid_play x,layout]
      unfold after away track erase q
      split <;> grind
    have ac : allows v.active z := .inr ((next_active u true a z).trans (aim_open leg))
    have o := (move_iff v z q).mpr ⟨ac,leg⟩
    have goal := force_send next sound.over ac leg
    have sound2 := sound.move (x:=false) o (by simp)
    have low' : 1≤charge (v.play false (z,q)) b := by
      have cx := cost_step x true b
      have co := cost_step o false b
      simp [Ne.symm ab] at cx
      simp at co
      unfold v at *
      omega
    have ba' : digit ((v.play false (z,q)).atF b) a = 2 := by
      rw [cells_after o]
      unfold v
      rw [cells_after x]
      simp [color,ba,Ne.symm ab]
    have more : size (expand P z) = size P + 1 := insert_eq pz
    have curr := next_active v false z q
    by_cases eq : z=b
    · have loop : digit ((v.play false (z,q)).atF b) b = 2 := by
        rw [cells_after o];simp [q,eq,color]
      have lay : grid (v.play false (z,q)) = after a (expand P z) j b b := by
        rw [grid_play o]
        unfold v
        rw [grid_play x,layout]
        unfold after away track erase expand q
        grind
      have qb : q=b := by simp [q,eq]
      rw [qb] at curr goal
      rw [qb] at sound2 low' ba' loop lay
      exact doubled ab (by unfold expand;grind) (by unfold expand;grind)
        ja jb (.inr eq.symm) col kj stop sound2 ba' loop low' lay curr (by omega) goal
    have lay : grid (v.play false (z,q)) = after a (expand P z) j b a := by
      rw [grid_play o]
      unfold v
      rw [grid_play x,layout]
      unfold after away track erase expand q
      grind
    have qa : q=a := by simp [q,eq]
    rw [qa] at curr goal sound2 low' ba' lay
    exact ih (by unfold expand;grind) (by unfold expand;grind)
      (by unfold expand;grind) sound2 ba' low' lay curr (by omega) goal

theorem real_wrong (s : Sent u a P j) (ja : j≠a) (pj : ¬P j) (leg : (j,b) ∈ u.moves) :
    Sound (u.play true (j,b)) a b ∧ 2 ≤ charge (u.play true (j,b)) b := by
  have cost (i : Sq) : 2 ≤ charge (u.play true (j,b)) i := by
    have low := cost_step leg true i
    simp at low
    by_cases same : i=j
    · subst i
      have := (s.gap j).2 ja pj
      simp at low
      omega
    have := (s.gap i).1
    simp [same] at low
    omega
  exact ⟨fun i _ => cost i,cost b⟩

theorem fresh (s : Sent u a P j) (ab : a≠b) (pa : ¬P a) (pj : ¬P j) (ja : j≠a)
    (jb : j≠b) (pb : ¬P b) (col : through a b k) (kj : k≠j)
    (stop : Stops a b k) (leg : (j,b) ∈ u.moves)
    (limit : n+size P≤20) : ¬ Force (2*n+1) false (u.play true (j,b)) := by
  intro win
  obtain ⟨well,low⟩ := real_wrong s ja pj leg
  let v := u.play true (j,b)
  have ok : grid v b a := by
    unfold v
    rw [grid_play leg,s.layout]
    unfold erase track
    grind
  have ac : allows v.active b := .inr ((next_active u true j b).trans (aim_open ok))
  have goal := force_send win well.over ac ok
  have o := (move_iff v b a).mpr ⟨ac,ok⟩
  have afterO := well.move (x:=false) o (by simp)
  have new : grid (v.play false (b,a)) = after a P j b a := by
    rw [grid_play o]
    unfold v
    rw [grid_play leg,s.layout]
    rfl
  have here : digit ((v.play false (b,a)).atF b) a = 2 := by
    rw [cells_after o];simp [color]
  have cb : 1 ≤ charge (v.play false (b,a)) b := by
    have d := cost_step o false b
    simp at d
    unfold v at *
    omega
  exact before_double ab pa pj ja jb pb col kj stop afterO here cb new
    (next_active v false b a) limit goal

#print axioms fresh

end Center
end
end UT3.Kernel
