import Triples.Route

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

def without (S : Sites) (p : Sq) : Sites := fun i => S i ∧ i ≠ p

def supply (e : Grid) (S : Sites) (i : Sq) : Nat := size (fun j => e i j ∧ S j)

/-- Each unused target has its loop and one further exit. A sparse row
may instead send only to exempt rows that themselves have enough exits.
A row can be both exempt and a target. It still counts at most once in T. -/
structure Ample (n : Nat) (e : Grid) (T I : Sites) : Prop where
  many : n ≤ size T
  fresh : ∀ p, T p → e p p ∧ ∃ q, q≠p ∧ e p q
  rows : ∀ i, n ≤ supply e T i ∨ ∀ j, e i j → I j ∧ n ≤ supply e T j

theorem Ample.reduce {n : Nat} {e w : Grid} {T I : Sites} {g : Sq}
    (h : Ample (n+1) e T I)
    (sub : ∀ i j, w i j → e i j)
    (out : ∀ i, without T g i → ∀ j, e i j → w i j)
    (into : ∀ j, without T g j → ∀ i, e i j → w i j) :
    Ample n w (without T g) I := by
  have less (i : Sq) (good : n+1 ≤ supply e T i) : n ≤ supply w (without T g) i := by
    have size1 := drop_le (fun j => e i j ∧ T j) g
    have cmp : size (fun j => (e i j ∧ T j) ∧ j≠g) ≤ supply w (without T g) i :=
      size_mono fun j hj => ⟨into j ⟨hj.1.2,hj.2⟩ i hj.1.1, hj.1.2,hj.2⟩
    unfold supply at good
    omega
  constructor
  · have := drop_le T g
    have := h.many
    unfold without
    omega
  · intro p hp
    obtain ⟨loop,q,hq,eq⟩ := h.fresh p hp.1
    exact ⟨out _ hp _ loop,q,hq,out _ hp _ eq⟩
  · intro i
    rcases h.rows i with hi|hi
    · exact .inl (less i hi)
    · right
      intro j he
      obtain ⟨b,c⟩ := hi _ (sub _ _ he)
      exact ⟨b,less _ c⟩

theorem Ample.omit {n : Nat} {e : Grid} {T I : Sites} (h : Ample (n+1) e T I)
    (p : Sq) : Ample n e (without T p) I :=
  h.reduce (fun _ _ z => z) (fun _ _ _ z => z) (fun _ _ _ z => z)

/-- One turn of O, after X has used an edge from an already visited row. -/
theorem Ample.send {n : Nat} {e : Grid} {T I : Sites} {i j : Sq} {B : Goal}
    (h : Ample (n+1) e T I) (hi : ¬T i)
    (play : Replies (n+1) (erase e i j) (aim (erase e i j) j) B) :
    ∃ g w, (T g ∨ I g) ∧ Ample n w (without T g) I ∧ Race (n+1) w (some g) B := by
  have run (q g : Sq) (cover : T g ∨ I g) (allowed : allows (aim (erase e i j) j) q)
      (ok : erase e i j q g) (first : T j → j=g) (source : T q → q=g)
      (remain : ∃ r, erase (erase e i j) q g g r) :
      ∃ g w, (T g ∨ I g) ∧ Ample n w (without T g) I ∧ Race (n+1) w (some g) B := by
    refine ⟨g,_,cover,?_,play.send allowed ok remain⟩
    apply h.reduce
    · exact fun _ _ p => p.1.1
    · unfold without erase
      grind
    · unfold without erase
      grind
  have loop (p : Sq) (hp : T p) (allow : allows (aim (erase e i j) j) p)
      (first : T j → j=p) :
      ∃ g w, (T g ∨ I g) ∧ Ample n w (without T g) I ∧ Race (n+1) w (some g) B := by
    obtain ⟨a,q,b,c⟩ := h.fresh _ hp
    apply run p p (.inl hp) allow ⟨a,by grind⟩ first (fun _ => rfl)
    exact ⟨q,⟨c,by grind⟩,by grind⟩
  by_cases hj : T j
  · have go : erase e i j j j := ⟨(h.fresh _ hj).1,by grind⟩
    exact loop j hj (Or.inr (aim_open go)) (fun _ => rfl)
  by_cases dead : emptyRow (erase e i j) j
  · obtain ⟨p,hp⟩ := pick (Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) h.many)
    exact loop p hp (Or.inl (aim_empty dead)) (fun z => (hj z).elim)
  rcases h.rows j with hj'|hj'
  · obtain ⟨g,eg,tg⟩ := pick (S:=fun g => e j g ∧ T g)
      (Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) hj')
    have ok : erase e i j j g := ⟨eg,by grind⟩
    apply run j g (.inl tg) (.inr (aim_open ok)) ok (fun z => (hj z).elim) (fun z => (hj z).elim)
    exact ⟨g,⟨(h.fresh _ tg).1,by grind⟩,by grind⟩
  · obtain ⟨g,ok⟩ : ∃ g, erase e i j j g :=
      Classical.byContradiction fun hx => dead fun g hg => hx ⟨g,hg⟩
    obtain ⟨ig,sg⟩ := hj' g ok.1
    obtain ⟨p,ep,tp⟩ := pick (S:=fun p => e g p ∧ T p)
      (Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) sg)
    apply run j g (.inr ig) (.inr (aim_open ok)) ok (fun z => (hj z).elim) (fun z => (hj z).elim)
    exact ⟨p,⟨ep,by grind⟩,by grind⟩

def SpreadTo (T I : Sites) (i : Sq) (v : Profile) : Prop :=
  ∀ p, ¬ I p → v p ≤ 1 ∧ (p ≠ i → ¬ T p → v p = 0)

theorem Ample.go {n : Nat} {e : Grid} {i : Sq} {T I : Sites}
    (h : Ample n e T I) (hi : ¬T i) :
    Secure (n+1) e (some i) (SpreadTo T I i) := by
  induction n generalizing i e T with
  | zero =>
    intro B play
    rcases play.at with stop|⟨j,_,reply⟩
    · exact ⟨nilV,stop,by simp [SpreadTo,nilV]⟩
    refine ⟨add i nilV,reply.1 rfl,?_⟩
    intro p _
    by_cases he : p=i <;> simp [add,nilV,he]
  | succ n ih =>
    intro B play
    rcases play.at with stop|⟨j,_,reply⟩
    · exact ⟨nilV,stop,by simp [SpreadTo,nilV]⟩
    obtain ⟨g,w,hg,hw,restart⟩ := h.send hi reply
    obtain ⟨v,hv,s⟩ := ih hw (by simp [without]) _ restart
    refine ⟨add i v,hv,?_⟩
    intro p hp
    obtain ⟨cap,empty⟩ := s p hp
    by_cases he : p=i
    · subst p
      have z := empty (by grind) (by unfold without; grind)
      simp [z]
    · rw [add_other he]
      exact ⟨cap,fun _ hn => empty (by grind) (fun h => hn h.1)⟩

theorem somePoint : ∃ _p : Sq, True := pick (by rw [size_all]; omega)

theorem Ample.spread {n : Nat} {e : Grid} {g : Option Sq} {T I : Sites}
    (h : Ample n e T I) : Secure n e g (fun v => ∃ i, SpreadTo T I i v) := by
  intro B play
  obtain ⟨p₀,_⟩ := somePoint (Sq:=Sq)
  cases n with
  | zero => exact ⟨nilV,play,p₀,by simp [SpreadTo,nilV]⟩
  | succ n =>
    rcases play.open with stop|⟨i,j,_,he,reply⟩
    · exact ⟨nilV,stop,p₀,by simp [SpreadTo,nilV]⟩
    have again : Race (n+1) e (some i) B :=
      Or.inr ⟨i,j,by simp,he,reply⟩
    obtain ⟨v,hv,cap⟩ := (h.omit i).go (i:=i) (by simp [without]) B again
    refine ⟨v,hv,i,?_⟩
    intro p hp
    have cp := cap p hp
    exact ⟨cp.1,fun ne ht => cp.2 ne (fun he => ht he.1)⟩

theorem short {n : Nat} {e : Grid} {g : Option Sq} (h : n ≤ 1) :
    Secure n e g (fun v => ∃ i, ∀ p, v p ≤ 1 ∧ (p ≠ i → v p = 0)) := by
  intro B play
  obtain ⟨p₀,_⟩ := somePoint (Sq:=Sq)
  cases n with
  | zero => exact ⟨nilV,play,p₀,by simp [nilV]⟩
  | succ n =>
    have : n = 0 := by omega
    subst n
    rcases play.open with stop|⟨i,j,_,_,reply⟩
    · exact ⟨nilV,stop,p₀,by simp [nilV]⟩
    refine ⟨add i nilV,reply.1 rfl,i,?_⟩
    intro p
    by_cases h : p=i <;> simp [add,nilV,h]


end
end Triples
