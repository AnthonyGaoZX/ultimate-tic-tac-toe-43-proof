import Triples.Spread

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

/- A clique of m targets together with at most one pendant pair.
An extra visit is possible if one repeat anywhere is allowed. -/
variable {e : GridV Sq} {Z T : SetV Sq} {i j k q : Sq} {v : ProfileV Sq} {n : Nat}
def Bonus (T : Sites) (i : Sq) (v : Profile) :=
  ∃ p : Sq, ∀ x, v x ≤ bit (x=i ∨ T x) + bit (x=p)

theorem Bonus.add (out : ¬T i) (tj : T j)
    (hv : Bonus (without T j) j v) : Bonus T i (Triples.add i v) := by
  obtain ⟨p,h⟩ := hv
  refine ⟨p,?_⟩
  intro x
  have step := h x
  have e : (x=j ∨ without T j x) ↔ T x := by unfold without; grind
  rw [propext e] at step
  by_cases xi : x=i
  · subst x
    rw [bit_false out] at step
    rw [add_here,bit_true (Or.inl rfl : i=i ∨ T i)]
    omega
  rw [add_other xi,propext (or_iff_right xi)]
  exact step

def Space (e : Grid) (i : Sq) := ∀ x, ∃ y, y≠x ∧ e i y

structure Pool (e : Grid) (Z T : Sites) : Prop where
  width : 3 ≤ size Z
  sub : ∀ x, T x → Z x
  into : ∀ x y, Z x → T y → e x y
  out : ∀ x y, T x → Z y → e x y

theorem Pool.ample (s : Pool e Z T) (dead : ∀ p, ¬Z p → emptyRow e p)
    (time : n ≤ size T) : Ample n e T (fun _ => False) := by
  refine ⟨time,?_,?_⟩
  · intro x tx
    have := s.width
    have := drop_le Z x
    obtain ⟨y,zy,ne⟩ := pick (S:=fun y => Z y ∧ y≠x) (by omega)
    exact ⟨s.into _ _ (s.sub _ tx) tx,y,ne,s.out _ _ tx zy⟩
  intro x
  by_cases zx : Z x
  · exact .inl (Nat.le_trans time (size_mono fun y t => ⟨s.into x y zx t,t⟩))
  exact .inr fun y a => (dead x zx y a).elim

theorem Pool.space (s : Pool e Z T) (tk : T k) (ik : i≠k) :
    Space (erase (erase e i j) q k) k := by
  intro x
  have small := union_bound (fun y => y=x) (fun y => y=k)
  have width := s.width
  have ex : size (fun y => y=x) = 1 := bit_unit x
  have ek : size (fun y => y=k) = 1 := bit_unit k
  obtain ⟨y,zy,ne⟩ := choose_outside (S:=Z) (T:=fun y => y=x ∨ y=k) (by omega)
  exact ⟨y,by grind,⟨s.out _ _ tk zy,by grind⟩,by grind⟩

theorem Pool.next (s : Pool e Z T) (ni : ¬T i)
    (eq : T j → j=k) (eq' : T q → q=k) :
    Pool (erase (erase e i j) q k) Z (without T k) := by
  refine ⟨s.width,fun x hx => s.sub x hx.1,?_,?_⟩
  · intro x y zx ty
    refine ⟨⟨s.into x y zx ty.1,?_⟩,?_⟩ <;> unfold without at ty <;> grind
  intro x y tx zy
  refine ⟨⟨s.out x y tx.1 zy,?_⟩,?_⟩ <;> unfold without at tx <;> grind

/-- The only edge with a source outside Z, if any, is yx. -/
def Pendant (e : Grid) (Z : Sites) :=
  ∀ y x, ¬Z y → e y x →
    (∀ r, e r y → r=x) ∧ (∀ z w, ¬Z z → e z w → z=y ∧ w=x)

theorem Pendant.sub {w : Grid} (h : Pendant e Z)
    (thin : ∀ i j, w i j → e i j) : Pendant w Z := by
  intro y x out arc
  obtain ⟨a,b⟩ := h y x out (thin _ _ arc)
  exact ⟨fun r t => a r (thin _ _ t),fun z v h t => b z v h (thin _ _ t)⟩

theorem bonus_go (s : Pool e Z T) (leaf : Pendant e Z) (room : Space e i)
    (zi : Z i) (ni : ¬T i) (time : n ≤ size T) :
    Secure (n+2) e (some i) (Bonus T i) := by
  induction n generalizing e i T with
  | zero =>
    intro B play
    rcases play.at with stop|⟨j,_,reply⟩
    · exact ⟨nilV,stop,i,fun _ => Nat.zero_le _⟩
    obtain ⟨y,ne,ey⟩ := room j
    have exists_move : ∃ q k, allows (aim (erase e i j) j) q ∧ erase e i j q k := by
      by_cases dead : emptyRow (erase e i j) j
      · exact ⟨i,y,.inl (aim_empty dead),ey,by grind⟩
      obtain ⟨x,ok⟩ : ∃ x, erase e i j j x :=
        Classical.byContradiction fun no => dead fun x hx => no ⟨x,hx⟩
      exact ⟨j,x,.inr (aim_open ok),ok⟩
    obtain ⟨q,k,allow,leg⟩ := exists_move
    obtain ⟨v,hv,p,cap⟩ := short (Nat.le_refl 1) _ (reply.2 q k allow leg)
    refine ⟨add i v,hv,p,?_⟩
    intro x
    have := cap x
    unfold add bit
    split <;> split <;> split <;> grind
  | succ n ih =>
    intro B play
    rcases play.at with stop|⟨j,ij,reply⟩
    · exact ⟨nilV,stop,i,fun _ => Nat.zero_le _⟩
    have run (q k : Sq) (tk : T k) (allow : allows (aim (erase e i j) j) q)
        (leg : erase e i j q k) (h : T j → j=k) (h' : T q → q=k) :
        ∃ v, B v ∧ Bonus T i v := by
      have ik : i≠k := fun eq => ni (eq.symm ▸ tk)
      have space := s.space (i:=i) (j:=j) (q:=q) tk ik
      obtain ⟨r,_,edge⟩ := space k
      have time' : n ≤ size (without T k) := by
        unfold without
        have := drop_eq tk
        omega
      obtain ⟨v,hv,ok⟩ := ih (s.next ni h h') (leaf.sub fun _ _ z => z.1.1)
        space (s.sub _ tk) (by simp [without]) time' _ (reply.send allow leg ⟨r,edge⟩)
      exact ⟨add i v,hv,ok.add ni tk⟩
    by_cases fresh : T j
    · have jj : erase e i j j j := ⟨s.into _ _ (s.sub _ fresh) fresh,by grind⟩
      exact run j j fresh (.inr (aim_open jj)) jj (fun _ => rfl) (fun _ => rfl)
    obtain ⟨k,tk⟩ := pick (S:=T) (by omega)
    by_cases zj : Z j
    · have jk : erase e i j j k := ⟨s.into _ _ zj tk,by grind⟩
      exact run j k tk (.inr (aim_open jk)) jk (by grind) (by grind)
    by_cases dead : emptyRow (erase e i j) j
    · exact run k k tk (.inl (aim_empty dead)) ⟨s.into _ _ (s.sub _ tk) tk,by grind⟩
        (by grind) (by grind)
    obtain ⟨x,jx⟩ : ∃ x, erase e i j j x :=
      Classical.byContradiction fun no => dead fun x hx => no ⟨x,hx⟩
    obtain ⟨inward,unique⟩ := leaf j x zj jx.1
    obtain rfl : i=x := inward _ ij
    let g := erase (erase e i j) j i
    have quiet : ∀ p, ¬Z p → emptyRow g p := by
      intro p np r arc
      exact arc.2 (unique _ _ np arc.1.1)
    have rest : Pool g Z T := by
      refine ⟨s.width,s.sub,?_,?_⟩
      · intro x y zx ty
        exact ⟨⟨s.into x y zx ty,by grind⟩,by grind⟩
      intro x y tx zy
      have := s.sub x tx
      exact ⟨⟨s.out x y tx zy,by grind⟩,by grind⟩
    have here := rest.into _ _ zi tk
    have again := reply.next jx ⟨k,here⟩
    obtain ⟨v,hv,ok⟩ := (rest.ample quiet time).go ni _ again
    refine ⟨add i v,hv,i,?_⟩
    intro x
    obtain ⟨one,other⟩ := ok x (by simp)
    unfold add bit
    split <;> split <;> grind

theorem bonus_clique (s : Pool e Z Z) (leaf : Pendant e Z)
    (outside : ∀ i j, ¬Z i → e i j → Z j) (time : n ≤ size Z + 1) :
    Secure n e none (fun v => ∃ p : Sq, ∀ x, v x ≤ 1 + bit (x=p)) := by
  intro B play
  by_cases small : n ≤ 1
  · obtain ⟨v,hv,x,ok⟩ := short small _ play
    exact ⟨v,hv,x,fun i => Nat.le_trans (ok _).1 (Nat.le_add_right _ _)⟩
  obtain ⟨k,rfl⟩ : ∃ k, n=k+2 := ⟨n-2,by omega⟩
  obtain ⟨y,_⟩ := somePoint (Sq:=Sq)
  rcases play.open with stop|⟨i,j,_,ij,reply⟩
  · exact ⟨nilV,stop,y,fun _ => Nat.zero_le _⟩
  by_cases zi : Z i
  · have room : Space e i := by
      intro x
      obtain ⟨z,zz,ne⟩ := pick (S:=fun z => Z z ∧ z≠x)
        (by have := drop_le Z x; have := s.width; omega)
      exact ⟨z,ne,s.into i z zi zz⟩
    have thin : Pool e Z (without Z i) :=
      ⟨s.width,fun _ h => h.1,fun _ _ t q => s.into _ _ t q.1,
        fun _ _ q t => s.out _ _ q.1 t⟩
    have left : k ≤ size (without Z i) := by unfold without; have := drop_eq zi; omega
    have forced : Race (k+2) e (some i) B := .inr ⟨i,j,by simp,ij,reply⟩
    obtain ⟨v,hv,p,ok⟩ := bonus_go thin leaf room zi (by simp [without]) left _ forced
    exact ⟨v,hv,p,fun x => Nat.le_trans (ok x) (Nat.add_le_add_right (bit_le _) _)⟩
  have zj := outside i j zi ij
  have jj : erase e i j j j := ⟨s.into _ _ zj zj,by grind⟩
  let g := erase (erase e i j) j j
  have quiet : ∀ p, ¬Z p → emptyRow g p := by
    intro q nq p arc
    exact arc.1.2 ((leaf i j zi ij).2 q p nq arc.1.1)
  have rest : Pool g Z (without Z j) := by
    refine ⟨s.width,fun _ h => h.1,?_,?_⟩
    · intro x r zx tr
      exact ⟨⟨s.into x r zx tr.1,by grind⟩,fun h => tr.2 h.2⟩
    intro x r tx zr
    have := tx.1
    exact ⟨⟨s.out x r tx.1 zr,by grind⟩,fun h => tx.2 h.1⟩
  have left : k ≤ size (without Z j) := by unfold without; have := drop_eq zj; omega
  obtain ⟨r,_,arc⟩ := s.space (j:=j) (q:=j) zj (show i≠j by grind) j
  obtain ⟨v,hv,ok⟩ := (rest.ample quiet left).go (i:=j) (by simp [without]) _
    (reply.next jj ⟨r,arc⟩)
  refine ⟨add i v,hv,i,?_⟩
  intro x
  have := (ok x (by simp)).1
  unfold add bit
  split <;> grind

end
end Triples
